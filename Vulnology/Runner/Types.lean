import Lean
import Vulnology.Core.Sha256

namespace Vulnology.Runner

open Lean
open Vulnology.Core

/-! ### Direct kernel Expr constructors (zero string codegen) -/

def boolExpr (b : Bool) : Expr :=
  mkConst (if b then ``Bool.true else ``Bool.false)

def intExpr (i : Int) : Expr :=
  match i with
  | .ofNat n => mkApp (mkConst ``Int.ofNat) (mkNatLit n)
  | .negSucc k => mkApp (mkConst ``Int.negSucc) (mkNatLit k)

def optExpr (ty : Expr) (f : α → Expr) : Option α → Expr
  | none => mkApp (mkConst ``Option.none [.zero]) ty
  | some x => mkApp2 (mkConst ``Option.some [.zero]) ty (f x)

def listExpr (ty : Expr) (f : α → Expr) (xs : List α) : Expr :=
  xs.foldr
    (fun x acc => mkApp3 (mkConst ``List.cons [.zero]) ty (f x) acc)
    (mkApp (mkConst ``List.nil [.zero]) ty)

def boolRefl (b : Bool) : Expr :=
  mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (boolExpr b)

def someBoolRefl (b : Bool) : Expr :=
  let optBoolTy := mkApp (mkConst ``Option [.zero]) (mkConst ``Bool)
  let someB := mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``Bool) (boolExpr b)
  mkApp2 (mkConst ``Eq.refl [.succ .zero]) optBoolTy someB

/-! ### Strict JSON field readers -/

def reqObj (j : Json) (ctx : String) : Except String Json :=
  match j with
  | .obj _ => .ok j
  | _ => .error s!"{ctx} must be a JSON object"

def reqBool (j : Json) (field : String) : Except String Bool :=
  match j.getObjVal? field with
  | .ok (.bool b) => .ok b
  | _ => .error s!"evidence.{field} must be a boolean"

def optBool (j : Json) (field : String) (default : Bool := false) : Except String Bool :=
  match j.getObjVal? field with
  | .error _ | .ok .null => .ok default
  | .ok (.bool b) => .ok b
  | _ => .error s!"evidence.{field} must be a boolean"

def reqOptBool (j : Json) (field : String) : Except String (Option Bool) :=
  match j.getObjVal? field with
  | .ok .null | .error _ => .ok none
  | .ok (.bool b) => .ok (some b)
  | _ => .error s!"evidence.{field} must be boolean or null"

def reqNat (j : Json) (field : String) : Except String Nat :=
  match j.getObjVal? field with
  | .ok (.num n) =>
    if n.exponent == 0 && n.mantissa ≥ 0 then .ok n.mantissa.toNat
    else .error s!"evidence.{field} must be a non-negative integer"
  | _ => .error s!"evidence.{field} must be a non-negative integer"

def reqInt (j : Json) (field : String) : Except String Int :=
  match j.getObjVal? field with
  | .ok (.num n) =>
    if n.exponent == 0 then .ok n.mantissa
    else .error s!"evidence.{field} must be an integer"
  | _ => .error s!"evidence.{field} must be an integer"

def optInt (j : Json) (field : String) (default : Int := 0) : Except String Int :=
  match j.getObjVal? field with
  | .error _ | .ok .null => .ok default
  | .ok (.num n) =>
    if n.exponent == 0 then .ok n.mantissa
    else .error s!"evidence.{field} must be an integer"
  | _ => .error s!"evidence.{field} must be an integer"

def reqOptInt (j : Json) (field : String) : Except String (Option Int) :=
  match j.getObjVal? field with
  | .error _ | .ok .null => .ok none
  | .ok (.num n) =>
    if n.exponent == 0 then .ok (some n.mantissa)
    else .error s!"evidence.{field} must be integer or null"
  | _ => .error s!"evidence.{field} must be integer or null"

def reqStr (j : Json) (field : String) : Except String String :=
  match j.getObjVal? field with
  | .ok (.str s) => .ok s
  | _ => .error s!"evidence.{field} must be a string"

def reqOptStr (j : Json) (field : String) : Except String (Option String) :=
  match j.getObjVal? field with
  | .error _ | .ok .null => .ok none
  | .ok (.str s) => .ok (some s)
  | _ => .error s!"evidence.{field} must be string or null"

def reqStrList (j : Json) (field : String) : Except String (List String) := do
  match j.getObjVal? field with
  | .ok (.arr arr) =>
    let mut out : List String := []
    for item in arr do
      match item with
      | .str s => out := out ++ [s]
      | _ => throw s!"evidence.{field} must be a list of strings"
    return out
  | _ => .error s!"evidence.{field} must be a list of strings"

def reqArr (j : Json) (field : String) : Except String (Array Json) :=
  match j.getObjVal? field with
  | .ok (.arr arr) => .ok arr
  | _ => .error s!"evidence.{field} must be a JSON array"

/-! ### Source binding validation (host IO boundary, executed once outside kernel) -/

structure VerifiedSource where
  id : String
  path : String
  sha256 : String
  startByte : Option Nat
  endByte : Option Nat
  fragmentSha256 : Option String

def VerifiedSource.toJson (s : VerifiedSource) : Json :=
  let base : List (String × Json) := [
    ("id", .str s.id),
    ("path", .str s.path),
    ("sha256", .str s.sha256)
  ]
  let withSpan := match s.startByte, s.endByte with
    | some sb, some eb => base ++ [("start_byte", .num sb), ("end_byte", .num eb)]
    | _, _ => base
  let withFrag := match s.fragmentSha256 with
    | some fh => withSpan ++ [("fragment_sha256", .str fh)]
    | none => withSpan
  Json.mkObj withFrag

private def isSafeRelativePath (rel : String) : Bool :=
  !rel.isEmpty &&
  !rel.startsWith "/" &&
  !rel.contains '\\' &&
  !rel.contains ':' &&
  !(rel.splitOn "/").any (fun seg => seg == ".." || seg == "")

def validateSources (baseDir : System.FilePath) (j : Json) :
    IO (Except String (List VerifiedSource)) := do
  match j.getObjVal? "sources" with
  | .error _ | .ok .null => return .ok []
  | .ok (.arr items) =>
    let mut seen : List String := []
    let mut out : List VerifiedSource := []
    for item in items do
      let .ok sid := item.getObjValAs? String "id"
        | return .error "source entry missing string 'id'"
      if seen.contains sid then
        return .error s!"duplicate source id: {sid}"
      seen := sid :: seen
      let .ok rel := item.getObjValAs? String "path"
        | return .error s!"source '{sid}' missing string 'path'"
      if !isSafeRelativePath rel then
        return .error s!"source path escapes base_dir: {rel}"
      let .ok digest := item.getObjValAs? String "sha256"
        | return .error s!"source '{sid}' missing string 'sha256'"
      if !Sha256.isValidHex digest then
        return .error s!"invalid sha256 for {rel}"
      let fullPath := baseDir / rel
      let bytes ← try
        IO.FS.readBinFile fullPath
      catch _ =>
        return .error s!"invalid source path: {rel}"
      let actual := Sha256.digestHex bytes
      if actual != digest then
        return .error s!"digest mismatch: {rel}"
      let mut startOpt : Option Nat := none
      let mut endOpt : Option Nat := none
      let mut fragOpt : Option String := none
      let hasStart := (item.getObjVal? "start_byte").isOk
      let hasEnd := (item.getObjVal? "end_byte").isOk
      if hasStart || hasEnd then
        let .ok sb := item.getObjValAs? Nat "start_byte"
          | return .error s!"invalid start_byte for {sid}"
        let .ok eb := item.getObjValAs? Nat "end_byte"
          | return .error s!"invalid end_byte for {sid}"
        if !(sb < eb && eb ≤ bytes.size) then
          return .error s!"invalid byte span {sb}..{eb} for {sid}"
        startOpt := some sb
        endOpt := some eb
        match item.getObjVal? "fragment_sha256" with
        | .ok (.str wantFrag) =>
          if !Sha256.isValidHex wantFrag then
            return .error s!"invalid fragment_sha256 for {sid}"
          let slice := bytes.extract sb eb
          let actualFrag := Sha256.digestHex slice
          if actualFrag != wantFrag then
            return .error s!"fragment digest mismatch for {sid}"
          fragOpt := some wantFrag
        | .ok _ => return .error s!"invalid fragment_sha256 for {sid}"
        | .error _ => pure ()
      out := out ++ [⟨sid, rel, digest, startOpt, endOpt, fragOpt⟩]
    return .ok out
  | .ok _ => return .error "'sources' must be a list"

/-! ### Declarative CWE Specification & Parent-Lift Metadata -/

/-- Verification mode:
    - `decidable`: `∀ e, check e = true ↔ P e` (proves `P e` or refutes `¬ P e`)
    - `witness`: `∀ e, check e = true → P e` (existential/trace witness: proves `P e` on valid trace,
      rejects non-triggering trace without overclaiming `¬ P e`) -/
inductive CheckMode where
  | decidable
  | witness
  deriving DecidableEq

/-- A declarative parent-CWE lift theorem checked directly by the Lean 4 kernel.
    The target proposition type is automatically extracted from `liftThm`'s kernel signature. -/
structure LiftSpec where
  parentCwe : String
  declName : Name
  requiresDecl : Name
  liftThm : Name
  extraArgs : Array Expr := #[]

/-- A registered CWE with direct typed-evidence kernel verification.
    The evidence type and CWE proposition are automatically extracted from `soundThm`. -/
structure CWESpec where
  cwe : String
  mode : CheckMode := .decidable
  checkFn : Name
  soundThm : Name
  encode : Json → Except String Expr
  lifts : List LiftSpec := []

end Vulnology.Runner
