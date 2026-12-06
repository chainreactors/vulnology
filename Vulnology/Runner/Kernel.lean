import Lean
import Vulnology.Core.Audit
import Vulnology.Core.Verify
import Vulnology.Runner.Types
import Vulnology.Runner.Registry

namespace Vulnology.Runner

open Lean
open Vulnology.Core

/-! ### In-process Lean 4 C++ Kernel Verification & Axiom Audit -/

/-- Resolve `.olean` search directories from explicit flag, `VULNOLOGY_OLEAN_DIR`,
    local `.lake/build/lib/lean`, and the binary's sibling `../lib/lean`. -/
def resolveOleanDirs (optDir : Option System.FilePath := none) : IO (List System.FilePath) := do
  let mut dirs : List System.FilePath := []
  if let some d := optDir then
    dirs := dirs ++ [d]
  if let some envDir ← IO.getEnv "VULNOLOGY_OLEAN_DIR" then
    dirs := dirs ++ [System.FilePath.mk envDir]
  dirs := dirs ++ [System.FilePath.mk ".lake/build/lib/lean"]
  let appDir ← IO.appDir
  dirs := dirs ++ [appDir / ".." / "lib" / "lean"]
  return dirs

/-- Load the precompiled pure-Init adapter `.olean` environment once. -/
def loadKernelEnv (oleanDirs : List System.FilePath := []) : IO Environment := do
  let sysroot ← Lean.findSysroot
  Lean.initSearchPath sysroot oleanDirs
  Lean.importModules adapterImports {} (trustLevel := 0)

private def collectDeclAxioms (env : Environment) (declName : Name) : List Name :=
  let (_, st) := (CollectAxioms.collect declName).run env {}
  st.axioms.toList

private def auditDecls (env : Environment) (decls : List Name) : Except String (List String) := do
  let mut all : List Name := []
  for d in decls do
    for ax in collectDeclAxioms env d do
      if !allowedAxioms.contains ax then
        throw s!"forbidden kernel axiom in {d}: {ax}"
      if !all.contains ax then
        all := all ++ [ax]
  return (all.map (·.toString)).mergeSort (· < ·)

private def addKernelTheorem (env : Environment) (name : Name) (type value : Expr) :
    Except String Environment :=
  let decl := Declaration.thmDecl {
    name := name
    levelParams := []
    type := type
    value := value
  }
  match env.addDeclCore 0 decl none with
  | .ok env' => .ok env'
  | .error ex =>
    match ex with
    | .appTypeMismatch .. => .error "kernel rejected proof term (application type mismatch)"
    | .declTypeMismatch .. => .error "kernel rejected theorem (declaration type mismatch)"
    | .unknownConstant _ n => .error s!"kernel error: unknown constant {n}"
    | _ => .error "kernel rejected declaration"

/-- Extract `(evidenceType, predLam)` directly from the kernel signature of `soundThm`:
    - `decidable`: `∀ e : E, Iff (check e = true) (P e)`
    - `witness`:   `∀ e : E, check e = true → P e` -/
private def extractPredFromSound (env : Environment) (mode : CheckMode) (soundThm : Name) :
    Except String (Expr × Expr) := do
  let some info := env.find? soundThm
    | throw s!"missing soundness theorem in environment: {soundThm}"
  match info.type with
  | .forallE binderName evTy body binderInfo =>
    match mode with
    | .decidable =>
      -- body is `Iff (check (bvar 0) = true) (P (bvar 0))`
      if body.isAppOfArity ``Iff 2 then
        let propBody := body.appArg!
        return (evTy, Expr.lam binderName evTy propBody binderInfo)
      else
        throw s!"expected Iff in decidable soundness theorem {soundThm}"
    | .witness =>
      -- body is `∀ (_ : check (bvar 0) = true), P (bvar 1)`
      match body with
      | .forallE _ _ propBody _ =>
        -- Shift bvar indices down by 1 since the inner proof binder is unused in `P e`
        return (evTy, Expr.lam binderName evTy (propBody.lowerLooseBVars 1 1) binderInfo)
      | _ => throw s!"expected implication in witness soundness theorem {soundThm}"
  | _ => throw s!"expected ∀ binder in soundness theorem {soundThm}"

/-- Instantiate a lift theorem's `forallE` binders with `args` to obtain its exact target Prop. -/
private def instantiateLiftTarget (env : Environment) (liftThm : Name) (args : Array Expr) :
    Except String Expr := do
  let some info := env.find? liftThm
    | throw s!"missing lift theorem in environment: {liftThm}"
  let mut cur := info.type
  for arg in args do
    match cur with
    | .forallE _ _ body _ => cur := body.instantiate1 arg
    | _ => throw s!"lift theorem {liftThm} has fewer binders than arguments"
  return cur

private def mkVerdictJson (verdict cwe : String) (lifted : List String)
    (axioms : List String) (sources : List VerifiedSource) (elapsedMs : Float)
    (errMsg : Option String := none) : Json :=
  let base : List (String × Json) := [
    ("verdict", .str verdict),
    ("cwe", .str cwe),
    ("lifted_parents", Json.arr (lifted.map Json.str).toArray),
    ("axioms", Json.arr (axioms.map Json.str).toArray),
    ("verified_sources", Json.arr (sources.map VerifiedSource.toJson).toArray),
    ("elapsed_ms", Json.num (JsonNumber.mk (Int.ofNat (elapsedMs * 10.0).round.toUInt64.toNat) 1))
  ]
  let fields := match errMsg with
    | some e => base ++ [("error", .str e)]
    | none => base
  Json.mkObj fields

/-- Verify a single JSON evidence request directly against the in-process Lean 4 C++ kernel. -/
def verifyRequest (baseEnv : Environment) (baseDir : System.FilePath) (payload : Json) : IO Json := do
  let t0 ← IO.monoNanosNow
  let elapsedMs := fun (t1 : Nat) => (t1 - t0).toFloat / 1000000.0

  let .ok cwe := payload.getObjValAs? String "cwe"
    | return mkVerdictJson "rejected" "" [] [] [] (elapsedMs (← IO.monoNanosNow)) (some "request missing string 'cwe'")

  let some spec := findSpec cwe
    | return mkVerdictJson "rejected" cwe [] [] [] (elapsedMs (← IO.monoNanosNow)) (some s!"unsupported CWE: {cwe}")

  let expect := match payload.getObjValAs? String "expect" with
    | .ok s => s
    | .error _ => "vulnerable"
  if expect != "vulnerable" && expect != "safe" then
    return mkVerdictJson "rejected" cwe [] [] [] (elapsedMs (← IO.monoNanosNow)) (some s!"invalid expect value: {expect}")

  if expect == "safe" && spec.mode == .witness then
    return mkVerdictJson "rejected" cwe [] [] [] (elapsedMs (← IO.monoNanosNow))
      (some s!"{cwe} uses trace-witness verification; a single non-triggering trace cannot prove safety")

  -- Step 1: Validate external source digests & byte spans once at host IO boundary
  let sources ← match ← validateSources baseDir payload with
    | .ok s => pure s
    | .error err =>
      return mkVerdictJson "rejected" cwe [] [] [] (elapsedMs (← IO.monoNanosNow)) (some err)

  -- Step 2: Decode structured evidence JSON directly into a typed kernel Expr
  let evJson ← match payload.getObjVal? "evidence" with
    | .ok j => pure j
    | .error _ =>
      return mkVerdictJson "rejected" cwe [] [] sources (elapsedMs (← IO.monoNanosNow)) (some "request missing 'evidence'")

  let evExpr ← match spec.encode evJson with
    | .ok e => pure e
    | .error err =>
      return mkVerdictJson "rejected" cwe [] [] sources (elapsedMs (← IO.monoNanosNow)) (some err)

  -- Step 3: Extract exact evidence type and predicate lambda from the kernel environment
  let (evTy, predLam) ← match extractPredFromSound baseEnv spec.mode spec.soundThm with
    | .ok pair => pure pair
    | .error err =>
      return mkVerdictJson "rejected" cwe [] [] sources (elapsedMs (← IO.monoNanosNow)) (some err)

  let targetProp := match predLam with
    | .lam _ _ body _ => body.instantiate1 evExpr
    | _ => mkApp predLam evExpr
  let checkConst := mkConst spec.checkFn
  let soundConst := mkConst spec.soundThm

  let proveHelper := match spec.mode with
    | .decidable => ``of_check_true
    | .witness => ``of_witness_true
  let proveTerm := mkAppN (mkConst proveHelper) #[
    evTy, predLam, checkConst, soundConst, evExpr, boolRefl true
  ]
  let refuteProp := mkApp (mkConst ``Not) targetProp
  let refuteTerm := mkAppN (mkConst ``of_check_false) #[
    evTy, predLam, checkConst, soundConst, evExpr, boolRefl false
  ]

  -- Step 4: Submit theorem directly to the real Lean 4 C++ kernel (`Environment.addDeclCore`)
  if expect == "safe" then
    match addKernelTheorem baseEnv `_safe refuteProp refuteTerm with
    | .ok env1 =>
      match auditDecls env1 [`_safe] with
      | .ok axioms =>
        return mkVerdictJson "safe" cwe [] axioms sources (elapsedMs (← IO.monoNanosNow))
      | .error err =>
        return mkVerdictJson "rejected" cwe [] [] sources (elapsedMs (← IO.monoNanosNow)) (some err)
    | .error err =>
      return mkVerdictJson "overclaim_rejected" cwe [] [] sources (elapsedMs (← IO.monoNanosNow)) (some err)

  match addKernelTheorem baseEnv `_claim targetProp proveTerm with
  | .ok env1 =>
    -- Automatically attempt every registered parent-CWE lift in the kernel;
    -- conditional lifts succeed iff the Lean 4 kernel accepts their premises on `evExpr`.
    let mut curEnv := env1
    let mut provedDecls : List Name := [`_claim]
    let mut lifted : List String := []
    for lift in spec.lifts do
      if provedDecls.contains lift.requiresDecl then
        let args := #[evExpr, mkConst lift.requiresDecl] ++ lift.extraArgs
        match instantiateLiftTarget curEnv lift.liftThm args with
        | .ok liftProp =>
          let liftProof := mkAppN (mkConst lift.liftThm) args
          match addKernelTheorem curEnv lift.declName liftProp liftProof with
          | .ok envNext =>
            curEnv := envNext
            provedDecls := provedDecls ++ [lift.declName]
            lifted := lifted ++ [lift.parentCwe]
          | .error _ => pure ()
        | .error _ => pure ()
    match auditDecls curEnv provedDecls with
    | .ok axioms =>
      return mkVerdictJson "proved" cwe lifted axioms sources (elapsedMs (← IO.monoNanosNow))
    | .error err =>
      return mkVerdictJson "rejected" cwe [] [] sources (elapsedMs (← IO.monoNanosNow)) (some err)
  | .error claimErr =>
    match spec.mode with
    | .witness =>
      -- Witness trace did not trigger the vulnerability; reject without overclaiming `¬ P`
      return mkVerdictJson "rejected" cwe [] [] sources (elapsedMs (← IO.monoNanosNow))
        (some "witness trace did not establish the vulnerability")
    | .decidable =>
      match addKernelTheorem baseEnv `_refuted refuteProp refuteTerm with
      | .ok envRef =>
        match auditDecls envRef [`_refuted] with
        | .ok axioms =>
          return mkVerdictJson "refuted" cwe [] axioms sources (elapsedMs (← IO.monoNanosNow))
        | .error err =>
          return mkVerdictJson "rejected" cwe [] [] sources (elapsedMs (← IO.monoNanosNow)) (some err)
      | .error _ =>
        return mkVerdictJson "rejected" cwe [] [] sources (elapsedMs (← IO.monoNanosNow)) (some claimErr)

end Vulnology.Runner
