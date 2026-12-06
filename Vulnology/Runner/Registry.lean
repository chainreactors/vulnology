import Vulnology.Runner.Types
import Vulnology.Adapters.AccessControl
import Vulnology.Adapters.BufferBounds
import Vulnology.Adapters.SQLInjection
import Vulnology.Adapters.CommandInjection
import Vulnology.Adapters.Numeric
import Vulnology.Adapters.PathTraversal
import Vulnology.Adapters.HttpQuery
import Vulnology.Adapters.WebSecurity
import Vulnology.Adapters.Authentication
import Vulnology.Adapters.DeserializationAndCode
import Vulnology.Adapters.MemoryAndResource
import Vulnology.Adapters.Concurrency

namespace Vulnology.Runner

open Lean
open Vulnology.Adapters.AccessControl
open Vulnology.Adapters.BufferBounds
open Vulnology.Adapters.SQLInjection
open Vulnology.Adapters.CommandInjection
open Vulnology.Adapters.Numeric
open Vulnology.Adapters.PathTraversal
open Vulnology.Adapters.HttpQuery
open Vulnology.Adapters.WebSecurity
open Vulnology.Adapters.Authentication
open Vulnology.Adapters.DeserializationAndCode
open Vulnology.Adapters.MemoryAndResource
open Vulnology.Adapters.Concurrency

/-! ### Evidence JSON -> direct kernel Expr encoders -/

private def encodeAuthz (j : Json) : Except String Expr := do
  let _ ← reqObj j "evidence"
  return mkAppN (mkConst ``AuthzEvidence.mk) #[
    boolExpr (← reqBool j "in_scope"),
    boolExpr (← reqBool j "required"),
    boolExpr (← reqBool j "intended"),
    boolExpr (← reqBool j "specified"),
    boolExpr (← reqBool j "effective"),
    optExpr (mkConst ``Bool) boolExpr (← reqOptBool j "check")
  ]

private def encodeBuffer (j : Json) : Except String Expr := do
  let _ ← reqObj j "evidence"
  let opExpr ← match ← reqStr j "op" with
    | "read" => pure (mkConst ``BufferOp.read)
    | "write" => pure (mkConst ``BufferOp.write)
    | _ => .error "evidence.op must be 'read' or 'write'"
  return mkAppN (mkConst ``BufferEvidence.mk) #[
    boolExpr (← reqBool j "in_scope"),
    mkNatLit (← reqNat j "extent"),
    intExpr (← reqInt j "offset"),
    opExpr
  ]

private def encodeSQLi (j : Json) : Except String Expr := do
  let _ ← reqObj j "evidence"
  return mkAppN (mkConst ``SQLInjectionEvidence.mk) #[
    boolExpr (← reqBool j "in_scope"),
    boolExpr (← reqBool j "received"),
    boolExpr (← reqBool j "externally_influenced"),
    boolExpr (← reqBool j "constructed"),
    boolExpr (← reqBool j "contains_special_element"),
    boolExpr (← reqBool j "accesses_data_store"),
    boolExpr (← reqBool j "is_sql"),
    boolExpr (← reqBool j "preserves_intended_meaning")
  ]

private def encodeCmdInj (j : Json) : Except String Expr := do
  let _ ← reqObj j "evidence"
  return mkAppN (mkConst ``CommandInjectionEvidence.mk) #[
    boolExpr (← reqBool j "in_scope"),
    boolExpr (← reqBool j "received"),
    boolExpr (← reqBool j "externally_influenced"),
    boolExpr (← reqBool j "constructed"),
    boolExpr (← reqBool j "contains_special_element"),
    boolExpr (← reqBool j "is_os_command"),
    boolExpr (← reqBool j "preserves_intended_meaning")
  ]

private def encodeNumeric (j : Json) : Except String Expr := do
  let _ ← reqObj j "evidence"
  let lower ← reqInt j "lower"
  let upper ← reqInt j "upper"
  let left ← optInt j "left" 0
  let right ← optInt j "right" 0
  let exact ← optInt j "exact" (left - right)
  return mkAppN (mkConst ``NumericEvidence.mk) #[
    boolExpr (← reqBool j "in_scope"),
    intExpr lower, intExpr upper, intExpr left, intExpr right, intExpr exact,
    optExpr (mkConst ``Int) intExpr (← reqOptInt j "produced"),
    boolExpr (← reqBool j "approved_result"),
    boolExpr (← reqBool j "consumed_for_security")
  ]

private def encodePathTraversal (j : Json) : Except String Expr := do
  let _ ← reqObj j "evidence"
  return mkAppN (mkConst ``PathTraversalEvidence.mk) #[
    boolExpr (← reqBool j "in_scope"),
    boolExpr (← reqBool j "supplied"),
    boolExpr (← reqBool j "externally_constructed"),
    boolExpr (← reqBool j "special_resolution"),
    boolExpr (← reqBool j "resolves"),
    boolExpr (← reqBool j "beneath_root"),
    boolExpr (← reqBool j "parent_traversal"),
    boolExpr (← reqBool j "base_redirection"),
    boolExpr (← reqBool j "used_resource")
  ]

private def encodeHttpQuery (j : Json) : Except String Expr := do
  let _ ← reqObj j "evidence"
  let strTy := mkConst ``String
  return mkAppN (mkConst ``CWE.HttpQuery.Receipt.mk) #[
    strTy, strTy,
    optExpr strTy mkStrLit (← reqOptStr j "method"),
    listExpr strTy mkStrLit (← reqStrList j "units"),
    listExpr strTy mkStrLit (← reqStrList j "sensitive")
  ]

private def encodeXSS (j : Json) : Except String Expr := do
  let _ ← reqObj j "evidence"
  return mkAppN (mkConst ``XSSEvidence.mk) #[
    boolExpr (← reqBool j "in_scope"),
    boolExpr (← reqBool j "received"),
    boolExpr (← reqBool j "externally_influenced"),
    boolExpr (← reqBool j "constructed"),
    boolExpr (← reqBool j "contains_special_element"),
    boolExpr (← reqBool j "preserves_intended_meaning"),
    boolExpr (← reqBool j "cross_principal"),
    boolExpr (← reqBool j "browser_active_control")
  ]

private def encodeSSRF (j : Json) : Except String Expr := do
  let _ ← reqObj j "evidence"
  return mkAppN (mkConst ``SSRFEvidence.mk) #[
    boolExpr (← reqBool j "is_server"),
    boolExpr (← reqBool j "received_url"),
    boolExpr (← reqBool j "fetched_destination"),
    boolExpr (← reqBool j "destination_expected"),
    boolExpr (← reqBool j "admits_unintended_destination")
  ]

private def encodeCSRF (j : Json) : Except String Expr := do
  let _ ← reqObj j "evidence"
  return mkAppN (mkConst ``CSRFEvidence.mk) #[
    boolExpr (← reqBool j "is_web"),
    boolExpr (← reqBool j "in_scope"),
    boolExpr (← reqBool j "received"),
    boolExpr (← reqBool j "must_validate"),
    boolExpr (← reqBool j "user_intended"),
    boolExpr (← reqBool j "unauthorized_initiator"),
    optExpr (mkConst ``Bool) boolExpr (← reqOptBool j "csrf_check")
  ]

private def encodeAuth (j : Json) : Except String Expr := do
  let _ ← reqObj j "evidence"
  return mkAppN (mkConst ``AuthEvidence.mk) #[
    boolExpr (← reqBool j "in_scope"),
    boolExpr (← reqBool j "reached"),
    boolExpr (← optBool j "required" true),
    boolExpr (← optBool j "has_claimed_identity" true),
    boolExpr (← optBool j "evidence_supports_claim" false),
    boolExpr (← optBool j "requires_provable_identity" false),
    boolExpr (← optBool j "significant_resources" false),
    optExpr (mkConst ``Bool) boolExpr (← reqOptBool j "check")
  ]

private def encodeHardCodedCred (j : Json) : Except String Expr := do
  let _ ← reqObj j "evidence"
  return mkAppN (mkConst ``HardCodedCredEvidence.mk) #[
    boolExpr (← reqBool j "in_scope"),
    boolExpr (← reqBool j "reached"),
    boolExpr (← reqBool j "has_credential"),
    boolExpr (← reqBool j "used"),
    boolExpr (← reqBool j "embedded"),
    boolExpr (← reqBool j "can_replace")
  ]

private def encodeCertValidation (j : Json) : Except String Expr := do
  let _ ← reqObj j "evidence"
  return mkAppN (mkConst ``CertValidationEvidence.mk) #[
    boolExpr (← reqBool j "in_scope"),
    boolExpr (← reqBool j "received"),
    boolExpr (← reqBool j "must_validate"),
    boolExpr (← reqBool j "certificate_valid"),
    optExpr (mkConst ``Bool) boolExpr (← reqOptBool j "check")
  ]

private def encodeDeserialization (j : Json) : Except String Expr := do
  let _ ← reqObj j "evidence"
  return mkAppN (mkConst ``DeserializationEvidence.mk) #[
    boolExpr (← reqBool j "origin_trusted"),
    boolExpr (← reqBool j "admissible"),
    boolExpr (← reqBool j "decoded"),
    boolExpr (← reqBool j "ensures_valid")
  ]

private def encodeCodeInjection (j : Json) : Except String Expr := do
  let _ ← reqObj j "evidence"
  return mkAppN (mkConst ``CodeInjectionEvidence.mk) #[
    boolExpr (← reqBool j "in_scope"),
    boolExpr (← reqBool j "received"),
    boolExpr (← reqBool j "externally_influenced"),
    boolExpr (← reqBool j "constructed"),
    boolExpr (← reqBool j "contains_special_element"),
    boolExpr (← reqBool j "reaches_code_use"),
    boolExpr (← reqBool j "preserves_intended_meaning")
  ]

private def encodeNullDeref (j : Json) : Except String Expr := do
  let _ ← reqObj j "evidence"
  return mkAppN (mkConst ``NullDerefEvidence.mk) #[
    boolExpr (← reqBool j "in_scope"),
    boolExpr (← reqBool j "dereferences"),
    boolExpr (← reqBool j "expected_valid"),
    boolExpr (← reqBool j "is_null")
  ]

private def encodeMemTrace (j : Json) : Except String Expr := do
  let _ ← reqObj j "evidence"
  let evStrs ← reqStrList j "events"
  let mut evExprs : List Expr := []
  for s in evStrs do
    match s with
    | "alloc" => evExprs := evExprs ++ [mkConst ``MemEvent.alloc]
    | "use" => evExprs := evExprs ++ [mkConst ``MemEvent.use]
    | "free" => evExprs := evExprs ++ [mkConst ``MemEvent.free]
    | other => throw s!"unknown memory trace event: {other} (expected alloc|use|free)"
  return mkAppN (mkConst ``MemTraceEvidence.mk) #[
    boolExpr (← reqBool j "in_scope"),
    listExpr (mkConst ``MemEvent) id evExprs
  ]

private def encodeResourceTrace (j : Json) : Except String Expr := do
  let _ ← reqObj j "evidence"
  let evStrs ← reqStrList j "events"
  let mut evExprs : List Expr := []
  for s in evStrs do
    match s with
    | "acquire" => evExprs := evExprs ++ [mkConst ``ResourceEvent.acquire]
    | "end_lifetime" => evExprs := evExprs ++ [mkConst ``ResourceEvent.endLifetime]
    | "release" => evExprs := evExprs ++ [mkConst ``ResourceEvent.release]
    | "corrupt_release" => evExprs := evExprs ++ [mkConst ``ResourceEvent.corruptRelease]
    | other => throw s!"unknown resource trace event: {other}"
  return mkAppN (mkConst ``ResourceTraceEvidence.mk) #[
    boolExpr (← reqBool j "in_scope"),
    boolExpr (← reqBool j "release_due"),
    listExpr (mkConst ``ResourceEvent) id evExprs
  ]

private def encodeConcurrency (j : Json) : Except String Expr := do
  let _ ← reqObj j "evidence"
  let arr ← reqArr j "events"
  let mut evExprs : List Expr := []
  for item in arr do
    let _ ← reqObj item "evidence.events[]"
    let op ← reqStr item "op"
    let actor ← reqNat item "actor"
    match op with
    | "enter_exclusive" => evExprs := evExprs ++ [mkApp (mkConst ``RaceAction.enterExclusive) (mkNatLit actor)]
    | "exit_exclusive" => evExprs := evExprs ++ [mkApp (mkConst ``RaceAction.exitExclusive) (mkNatLit actor)]
    | "modify" => evExprs := evExprs ++ [mkApp (mkConst ``RaceAction.modify) (mkNatLit actor)]
    | other => throw s!"unknown concurrency event op: {other}"
  return mkAppN (mkConst ``ConcurrencyEvidence.mk) #[
    boolExpr (← reqBool j "in_scope"),
    boolExpr (← reqBool j "shared"),
    boolExpr (← reqBool j "requires_exclusive"),
    listExpr (mkConst ``RaceAction) id evExprs
  ]

private def encodeToctou (j : Json) : Except String Expr := do
  let _ ← reqObj j "evidence"
  let evStrs ← reqStrList j "events"
  let mut evExprs : List Expr := []
  for s in evStrs do
    match s with
    | "check" => evExprs := evExprs ++ [mkConst ``ToctouAction.check]
    | "invalidate" => evExprs := evExprs ++ [mkConst ``ToctouAction.invalidate]
    | "restore" => evExprs := evExprs ++ [mkConst ``ToctouAction.restore]
    | "use" => evExprs := evExprs ++ [mkConst ``ToctouAction.use]
    | other => throw s!"unknown TOCTOU event: {other} (expected check|invalidate|restore|use)"
  return mkAppN (mkConst ``ToctouEvidence.mk) #[
    boolExpr (← reqBool j "in_scope"),
    listExpr (mkConst ``ToctouAction) id evExprs
  ]

/-! ### Declarative CWE Registry (12 adapter families, 31 direct CWEs / 38 with parent lifts) -/

def adapterImports : Array Import := #[
  { module := `Vulnology.Core.Verify },
  { module := `Vulnology.Adapters.AccessControl },
  { module := `Vulnology.Adapters.BufferBounds },
  { module := `Vulnology.Adapters.SQLInjection },
  { module := `Vulnology.Adapters.CommandInjection },
  { module := `Vulnology.Adapters.Numeric },
  { module := `Vulnology.Adapters.PathTraversal },
  { module := `Vulnology.Adapters.HttpQuery },
  { module := `Vulnology.Adapters.WebSecurity },
  { module := `Vulnology.Adapters.Authentication },
  { module := `Vulnology.Adapters.DeserializationAndCode },
  { module := `Vulnology.Adapters.MemoryAndResource },
  { module := `Vulnology.Adapters.Concurrency }
]

def registry : List CWESpec := [
  -- 1. Access Control
  { cwe := "CWE-862", checkFn := ``checkMissingAuthz, soundThm := ``checkMissingAuthz_sound, encode := encodeAuthz, lifts := [
      { parentCwe := "CWE-285", declName := `_lift_CWE_285, requiresDecl := `_claim, liftThm := ``lift_862_to_285 },
      { parentCwe := "CWE-284", declName := `_lift_CWE_284, requiresDecl := `_claim, liftThm := ``lift_862_to_284,
        extraArgs := #[boolRefl false, boolRefl true] }
    ] },
  { cwe := "CWE-863", checkFn := ``checkIncorrectAuthz, soundThm := ``checkIncorrectAuthz_sound, encode := encodeAuthz, lifts := [
      { parentCwe := "CWE-285", declName := `_lift_CWE_285, requiresDecl := `_claim, liftThm := ``lift_863_to_285 },
      { parentCwe := "CWE-284", declName := `_lift_CWE_284, requiresDecl := `_claim, liftThm := ``lift_863_to_284,
        extraArgs := #[someBoolRefl true, boolRefl true] }
    ] },
  { cwe := "CWE-285", checkFn := ``checkImproperAuthz, soundThm := ``checkImproperAuthz_sound, encode := encodeAuthz },
  { cwe := "CWE-284", checkFn := ``checkImproperAccessControl, soundThm := ``checkImproperAccessControl_sound, encode := encodeAuthz },

  -- 2. Buffer Bounds
  { cwe := "CWE-125", checkFn := ``checkOOBRead, soundThm := ``checkOOBRead_sound, encode := encodeBuffer, lifts := [
      { parentCwe := "CWE-119", declName := `_lift_CWE_119, requiresDecl := `_claim, liftThm := ``lift_125_to_119 }
    ] },
  { cwe := "CWE-787", checkFn := ``checkOOBWrite, soundThm := ``checkOOBWrite_sound, encode := encodeBuffer, lifts := [
      { parentCwe := "CWE-119", declName := `_lift_CWE_119, requiresDecl := `_claim, liftThm := ``lift_787_to_119 }
    ] },
  { cwe := "CWE-119", checkFn := ``checkImproperBufferBounds, soundThm := ``checkImproperBufferBounds_sound, encode := encodeBuffer },

  -- 3. SQL Injection
  { cwe := "CWE-89", checkFn := ``checkSQLInjection, soundThm := ``checkSQLInjection_sound, encode := encodeSQLi, lifts := [
      { parentCwe := "CWE-943", declName := `_lift_CWE_943, requiresDecl := `_claim, liftThm := ``lift_89_to_943 },
      { parentCwe := "CWE-74", declName := `_lift_CWE_74, requiresDecl := `_lift_CWE_943, liftThm := ``lift_943_to_74 },
      { parentCwe := "CWE-138", declName := `_lift_CWE_138, requiresDecl := `_lift_CWE_74, liftThm := ``Vulnology.Adapters.SQLInjection.lift_74_to_138 }
    ] },

  -- 4. Command Injection
  { cwe := "CWE-78", checkFn := ``checkOSCommandInjection, soundThm := ``checkOSCommandInjection_sound, encode := encodeCmdInj, lifts := [
      { parentCwe := "CWE-77", declName := `_lift_CWE_77, requiresDecl := `_claim, liftThm := ``lift_78_to_77 },
      { parentCwe := "CWE-74", declName := `_lift_CWE_74, requiresDecl := `_lift_CWE_77, liftThm := ``lift_77_to_74 },
      { parentCwe := "CWE-138", declName := `_lift_CWE_138, requiresDecl := `_lift_CWE_74, liftThm := ``Vulnology.Adapters.CommandInjection.lift_74_to_138 }
    ] },
  { cwe := "CWE-77", checkFn := ``checkCommandInjection, soundThm := ``checkCommandInjection_sound, encode := encodeCmdInj, lifts := [
      { parentCwe := "CWE-74", declName := `_lift_CWE_74, requiresDecl := `_claim, liftThm := ``lift_77_to_74 },
      { parentCwe := "CWE-138", declName := `_lift_CWE_138, requiresDecl := `_lift_CWE_74, liftThm := ``Vulnology.Adapters.CommandInjection.lift_74_to_138 }
    ] },

  -- 5. Numeric Overflow & Underflow
  { cwe := "CWE-190", checkFn := ``checkIntegerOverflow, soundThm := ``checkIntegerOverflow_sound, encode := encodeNumeric, lifts := [
      { parentCwe := "CWE-682", declName := `_lift_CWE_682, requiresDecl := `_claim, liftThm := ``lift_190_to_682,
        extraArgs := #[boolRefl true] }
    ] },
  { cwe := "CWE-191", checkFn := ``checkIntegerUnderflow, soundThm := ``checkIntegerUnderflow_sound, encode := encodeNumeric, lifts := [
      { parentCwe := "CWE-682", declName := `_lift_CWE_682, requiresDecl := `_claim, liftThm := ``lift_191_to_682,
        extraArgs := #[boolRefl true] }
    ] },

  -- 6. Path Traversal
  { cwe := "CWE-23", checkFn := ``checkRelativePathTraversal, soundThm := ``checkRelativePathTraversal_sound, encode := encodePathTraversal, lifts := [
      { parentCwe := "CWE-22", declName := `_lift_CWE_22, requiresDecl := `_claim, liftThm := ``lift_23_to_22 },
      { parentCwe := "CWE-706", declName := `_lift_CWE_706, requiresDecl := `_lift_CWE_22, liftThm := ``lift_22_to_706,
        extraArgs := #[boolRefl true] }
    ] },
  { cwe := "CWE-36", checkFn := ``checkAbsolutePathTraversal, soundThm := ``checkAbsolutePathTraversal_sound, encode := encodePathTraversal, lifts := [
      { parentCwe := "CWE-22", declName := `_lift_CWE_22, requiresDecl := `_claim, liftThm := ``lift_36_to_22 },
      { parentCwe := "CWE-706", declName := `_lift_CWE_706, requiresDecl := `_lift_CWE_22, liftThm := ``lift_22_to_706,
        extraArgs := #[boolRefl true] }
    ] },
  { cwe := "CWE-22", checkFn := ``checkPathTraversal, soundThm := ``checkPathTraversal_sound, encode := encodePathTraversal, lifts := [
      { parentCwe := "CWE-706", declName := `_lift_CWE_706, requiresDecl := `_claim, liftThm := ``lift_22_to_706,
        extraArgs := #[boolRefl true] }
    ] },

  -- 7. HTTP Sensitive Query String
  { cwe := "CWE-598", checkFn := ``checkHttpQuery, soundThm := ``checkHttpQuery_sound, encode := encodeHttpQuery },

  -- 8. Web Security (XSS / SSRF / CSRF)
  { cwe := "CWE-79", checkFn := ``checkXSS, soundThm := ``checkXSS_sound, encode := encodeXSS, lifts := [
      { parentCwe := "CWE-74", declName := `_lift_CWE_74, requiresDecl := `_claim, liftThm := ``lift_79_to_74 },
      { parentCwe := "CWE-138", declName := `_lift_CWE_138, requiresDecl := `_lift_CWE_74, liftThm := ``Vulnology.Adapters.WebSecurity.lift_74_to_138 }
    ] },
  { cwe := "CWE-918", checkFn := ``checkSSRF, soundThm := ``checkSSRF_sound, encode := encodeSSRF },
  { cwe := "CWE-352", checkFn := ``checkCSRF, soundThm := ``checkCSRF_sound, encode := encodeCSRF },

  -- 9. Authentication, Hard-coded Credentials & Certificate Validation
  { cwe := "CWE-287", checkFn := ``checkImproperAuth, soundThm := ``checkImproperAuth_sound, encode := encodeAuth },
  { cwe := "CWE-306", checkFn := ``checkMissingCriticalAuth, soundThm := ``checkMissingCriticalAuth_sound, encode := encodeAuth, lifts := [
      { parentCwe := "CWE-287", declName := `_lift_CWE_287, requiresDecl := `_claim, liftThm := ``lift_306_to_287,
        extraArgs := #[boolRefl true, boolRefl true] }
    ] },
  { cwe := "CWE-798", checkFn := ``checkHardCodedCred, soundThm := ``checkHardCodedCred_sound, encode := encodeHardCodedCred },
  { cwe := "CWE-295", checkFn := ``checkCertValidation, soundThm := ``checkCertValidation_sound, encode := encodeCertValidation },

  -- 10. Deserialization & Code Injection
  { cwe := "CWE-502", checkFn := ``checkDeserialization, soundThm := ``checkDeserialization_sound, encode := encodeDeserialization },
  { cwe := "CWE-94", checkFn := ``checkCodeInjection, soundThm := ``checkCodeInjection_sound, encode := encodeCodeInjection, lifts := [
      { parentCwe := "CWE-74", declName := `_lift_CWE_74, requiresDecl := `_claim, liftThm := ``lift_94_to_74 },
      { parentCwe := "CWE-138", declName := `_lift_CWE_138, requiresDecl := `_lift_CWE_74, liftThm := ``Vulnology.Adapters.DeserializationAndCode.lift_74_to_138 }
    ] },

  -- 11. Memory & Resource Lifecycle (with explicit event traces)
  { cwe := "CWE-476", checkFn := ``checkNullDeref, soundThm := ``checkNullDeref_sound, encode := encodeNullDeref },
  { cwe := "CWE-416", mode := .witness, checkFn := ``checkUseAfterFree, soundThm := ``checkUseAfterFree_sound, encode := encodeMemTrace, lifts := [
      { parentCwe := "CWE-672", declName := `_lift_CWE_672, requiresDecl := `_claim, liftThm := ``lift_416_to_672 }
    ] },
  { cwe := "CWE-415", mode := .witness, checkFn := ``checkDoubleFree, soundThm := ``checkDoubleFree_sound, encode := encodeMemTrace },
  { cwe := "CWE-772", checkFn := ``checkMissingRelease, soundThm := ``checkMissingRelease_sound, encode := encodeResourceTrace, lifts := [
      { parentCwe := "CWE-404", declName := `_lift_CWE_404, requiresDecl := `_claim, liftThm := ``lift_772_to_404 }
    ] },
  { cwe := "CWE-404", checkFn := ``checkImproperRelease, soundThm := ``checkImproperRelease_sound, encode := encodeResourceTrace },

  -- 12. Concurrency & TOCTOU (`TransitionSystem.Runs` trace witnesses)
  { cwe := "CWE-362", mode := .witness, checkFn := ``checkConcurrentRace, soundThm := ``checkConcurrentRace_sound, encode := encodeConcurrency, lifts := [
      { parentCwe := "CWE-662", declName := `_lift_CWE_662, requiresDecl := `_claim, liftThm := ``lift_362_to_662 }
    ] },
  { cwe := "CWE-367", mode := .witness, checkFn := ``checkToctou, soundThm := ``checkToctou_sound, encode := encodeToctou }
]

def findSpec (cwe : String) : Option CWESpec :=
  registry.find? (fun s => s.cwe == cwe)

end Vulnology.Runner
