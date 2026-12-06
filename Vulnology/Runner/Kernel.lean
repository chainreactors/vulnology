import Lean
import Vulnology.Core.Audit
import Vulnology.Core.Verify
import Vulnology.Core.Sha256
import Vulnology.Adapters.AccessControl
import Vulnology.Adapters.BufferBounds
import Vulnology.Adapters.SQLInjection
import Vulnology.Adapters.CommandInjection
import Vulnology.Adapters.Numeric
import Vulnology.Adapters.PathTraversal
import Vulnology.Adapters.HttpQuery

namespace Vulnology.Runner

open Lean
open Vulnology.Core
open Vulnology.Adapters.AccessControl
open Vulnology.Adapters.BufferBounds
open Vulnology.Adapters.SQLInjection
open Vulnology.Adapters.CommandInjection
open Vulnology.Adapters.Numeric
open Vulnology.Adapters.PathTraversal
open Vulnology.Adapters.HttpQuery

/-! ### Kernel Expr constructors (direct constructor terms, zero string codegen) -/

private def boolExpr (b : Bool) : Expr :=
  mkConst (if b then ``Bool.true else ``Bool.false)

private def intExpr (i : Int) : Expr :=
  match i with
  | .ofNat n => mkApp (mkConst ``Int.ofNat) (mkNatLit n)
  | .negSucc k => mkApp (mkConst ``Int.negSucc) (mkNatLit k)

private def optExpr (ty : Expr) (f : α → Expr) : Option α → Expr
  | none => mkApp (mkConst ``Option.none [.zero]) ty
  | some x => mkApp2 (mkConst ``Option.some [.zero]) ty (f x)

private def listExpr (ty : Expr) (f : α → Expr) (xs : List α) : Expr :=
  xs.foldr
    (fun x acc => mkApp3 (mkConst ``List.cons [.zero]) ty (f x) acc)
    (mkApp (mkConst ``List.nil [.zero]) ty)

private def boolRefl (b : Bool) : Expr :=
  mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (boolExpr b)

/-! ### Strict JSON field readers -/

private def reqObj (j : Json) (ctx : String) : Except String Json :=
  match j with
  | .obj _ => .ok j
  | _ => .error s!"{ctx} must be a JSON object"

private def reqBool (j : Json) (field : String) : Except String Bool := do
  match j.getObjVal? field with
  | .ok (.bool b) => .ok b
  | _ => .error s!"evidence.{field} must be a boolean"

private def reqOptBool (j : Json) (field : String) : Except String (Option Bool) := do
  match j.getObjVal? field with
  | .ok .null => .ok none
  | .ok (.bool b) => .ok (some b)
  | .error _ => .ok none
  | _ => .error s!"evidence.{field} must be boolean or null"

private def reqNat (j : Json) (field : String) : Except String Nat := do
  match j.getObjVal? field with
  | .ok (.num n) =>
    if n.exponent == 0 && n.mantissa ≥ 0 then
      .ok n.mantissa.toNat
    else
      .error s!"evidence.{field} must be a non-negative integer"
  | _ => .error s!"evidence.{field} must be a non-negative integer"

private def reqInt (j : Json) (field : String) : Except String Int := do
  match j.getObjVal? field with
  | .ok (.num n) =>
    if n.exponent == 0 then
      .ok n.mantissa
    else
      .error s!"evidence.{field} must be an integer"
  | _ => .error s!"evidence.{field} must be an integer"

private def optInt (j : Json) (field : String) (default : Int := 0) : Except String Int := do
  match j.getObjVal? field with
  | .error _ => .ok default
  | .ok .null => .ok default
  | .ok (.num n) =>
    if n.exponent == 0 then .ok n.mantissa
    else .error s!"evidence.{field} must be an integer"
  | _ => .error s!"evidence.{field} must be an integer"

private def reqOptInt (j : Json) (field : String) : Except String (Option Int) := do
  match j.getObjVal? field with
  | .error _ => .ok none
  | .ok .null => .ok none
  | .ok (.num n) =>
    if n.exponent == 0 then .ok (some n.mantissa)
    else .error s!"evidence.{field} must be integer or null"
  | _ => .error s!"evidence.{field} must be integer or null"

private def reqStr (j : Json) (field : String) : Except String String := do
  match j.getObjVal? field with
  | .ok (.str s) => .ok s
  | _ => .error s!"evidence.{field} must be a string"

private def reqOptStr (j : Json) (field : String) : Except String (Option String) := do
  match j.getObjVal? field with
  | .error _ => .ok none
  | .ok .null => .ok none
  | .ok (.str s) => .ok (some s)
  | _ => .error s!"evidence.{field} must be string or null"

private def reqStrList (j : Json) (field : String) : Except String (List String) := do
  match j.getObjVal? field with
  | .ok (.arr arr) =>
    let mut out : List String := []
    for item in arr do
      match item with
      | .str s => out := out ++ [s]
      | _ => throw s!"evidence.{field} must be a list of strings"
    return out
  | _ => .error s!"evidence.{field} must be a list of strings"

/-! ### Evidence JSON -> kernel Expr encoders -/

private def encodeAuthz (j : Json) : Except String Expr := do
  let _ ← reqObj j "evidence"
  let inScope ← reqBool j "in_scope"
  let required ← reqBool j "required"
  let intended ← reqBool j "intended"
  let specified ← reqBool j "specified"
  let effective ← reqBool j "effective"
  let check ← reqOptBool j "check"
  return mkAppN (mkConst ``AuthzEvidence.mk) #[
    boolExpr inScope, boolExpr required, boolExpr intended,
    boolExpr specified, boolExpr effective, optExpr (mkConst ``Bool) boolExpr check
  ]

private def encodeBuffer (j : Json) : Except String Expr := do
  let _ ← reqObj j "evidence"
  let inScope ← reqBool j "in_scope"
  let extent ← reqNat j "extent"
  let offset ← reqInt j "offset"
  let opStr ← reqStr j "op"
  let opExpr ← match opStr with
    | "read" => pure (mkConst ``BufferOp.read)
    | "write" => pure (mkConst ``BufferOp.write)
    | _ => .error "evidence.op must be 'read' or 'write'"
  return mkAppN (mkConst ``BufferEvidence.mk) #[
    boolExpr inScope, mkNatLit extent, intExpr offset, opExpr
  ]

private def encodeSQLi (j : Json) : Except String Expr := do
  let _ ← reqObj j "evidence"
  let inScope ← reqBool j "in_scope"
  let received ← reqBool j "received"
  let ext ← reqBool j "externally_influenced"
  let cons ← reqBool j "constructed"
  let spec ← reqBool j "contains_special_element"
  let ds ← reqBool j "accesses_data_store"
  let isSql ← reqBool j "is_sql"
  let pres ← reqBool j "preserves_intended_meaning"
  return mkAppN (mkConst ``SQLInjectionEvidence.mk) #[
    boolExpr inScope, boolExpr received, boolExpr ext, boolExpr cons,
    boolExpr spec, boolExpr ds, boolExpr isSql, boolExpr pres
  ]

private def encodeCmdInj (j : Json) : Except String Expr := do
  let _ ← reqObj j "evidence"
  let inScope ← reqBool j "in_scope"
  let received ← reqBool j "received"
  let ext ← reqBool j "externally_influenced"
  let cons ← reqBool j "constructed"
  let spec ← reqBool j "contains_special_element"
  let isOs ← reqBool j "is_os_command"
  let pres ← reqBool j "preserves_intended_meaning"
  return mkAppN (mkConst ``CommandInjectionEvidence.mk) #[
    boolExpr inScope, boolExpr received, boolExpr ext, boolExpr cons,
    boolExpr spec, boolExpr isOs, boolExpr pres
  ]

private def encodeNumeric (j : Json) : Except String Expr := do
  let _ ← reqObj j "evidence"
  let inScope ← reqBool j "in_scope"
  let lower ← reqInt j "lower"
  let upper ← reqInt j "upper"
  let left ← optInt j "left" 0
  let right ← optInt j "right" 0
  let exact ← optInt j "exact" (left - right)
  let produced ← reqOptInt j "produced"
  let approved ← reqBool j "approved_result"
  let consumed ← reqBool j "consumed_for_security"
  return mkAppN (mkConst ``NumericEvidence.mk) #[
    boolExpr inScope, intExpr lower, intExpr upper, intExpr left, intExpr right,
    intExpr exact, optExpr (mkConst ``Int) intExpr produced,
    boolExpr approved, boolExpr consumed
  ]

private def encodePathTraversal (j : Json) : Except String Expr := do
  let _ ← reqObj j "evidence"
  let inScope ← reqBool j "in_scope"
  let supplied ← reqBool j "supplied"
  let ext ← reqBool j "externally_constructed"
  let spec ← reqBool j "special_resolution"
  let resolves ← reqBool j "resolves"
  let beneath ← reqBool j "beneath_root"
  let parentTrav ← reqBool j "parent_traversal"
  let baseRedir ← reqBool j "base_redirection"
  let used ← reqBool j "used_resource"
  return mkAppN (mkConst ``PathTraversalEvidence.mk) #[
    boolExpr inScope, boolExpr supplied, boolExpr ext, boolExpr spec,
    boolExpr resolves, boolExpr beneath, boolExpr parentTrav,
    boolExpr baseRedir, boolExpr used
  ]

private def encodeHttpQuery (j : Json) : Except String Expr := do
  let _ ← reqObj j "evidence"
  let method ← reqOptStr j "method"
  let units ← reqStrList j "units"
  let sensitive ← reqStrList j "sensitive"
  let strTy := mkConst ``String
  return mkAppN (mkConst ``CWE.HttpQuery.Receipt.mk) #[
    strTy, strTy,
    optExpr strTy mkStrLit method,
    listExpr strTy mkStrLit units,
    listExpr strTy mkStrLit sensitive
  ]

/-! ### Source binding validation (host IO boundary, executed once outside kernel) -/

structure VerifiedSource where
  id : String
  path : String
  sha256 : String
  startByte : Option Nat
  endByte : Option Nat
  fragmentSha256 : Option String

private def VerifiedSource.toJson (s : VerifiedSource) : Json :=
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

private def validateSources (baseDir : System.FilePath) (j : Json) :
    IO (Except String (List VerifiedSource)) := do
  match j.getObjVal? "sources" with
  | .error _ => return .ok []
  | .ok .null => return .ok []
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

/-! ### CWE Specification & Parent-Lift Registry -/

/-- A parent-CWE lifting step checked directly by the Lean 4 kernel (`Environment.addDecl`). -/
structure LiftSpec where
  parentCwe : String
  declName : Name
  requiresDecl : Name
  /-- Construct `(targetProp, proofTerm)` given `(evExpr, sourceThmConst)`. -/
  build : Expr → Expr → Expr × Expr

/-- A registered CWE with direct typed-evidence kernel verification. -/
structure CWESpec where
  cwe : String
  evidenceType : Expr
  checkFn : Name
  soundThm : Name
  /-- Build the formal CWE proposition `P e` for a given evidence `Expr`. -/
  propFn : Expr → Expr
  encode : Json → Except String Expr
  lifts : List LiftSpec

private def mkAuthzProp (cweConst : Name) (e : Expr) : Expr :=
  mkApp3 (mkConst cweConst [.zero])
    (mkConst ``Unit) (mkApp (mkConst ``AuthzEvidence.toAuthz) e) (mkConst ``Unit.unit)

private def mkAccessProp (e : Expr) : Expr :=
  mkApp3 (mkConst ``CWE.ImproperAccessControl [.zero])
    (mkConst ``Unit)
    (mkApp2 (mkConst ``CWE.Authorization.access [.zero]) (mkConst ``Unit) (mkApp (mkConst ``AuthzEvidence.toAuthz) e))
    (mkConst ``Unit.unit)

private def mkBufferProp (cweConst : Name) (e : Expr) : Expr :=
  mkApp4 (mkConst cweConst [.zero, .zero])
    (mkConst ``Unit) (mkConst ``Unit)
    (mkApp (mkConst ``BufferEvidence.toAccess) e) (mkConst ``Unit.unit)

private def mkSQLProp (cweConst : Name) (e : Expr) : Expr :=
  mkApp5 (mkConst cweConst [.zero, .zero, .zero])
    (mkConst ``Unit) (mkConst ``Unit) (mkConst ``Unit)
    (mkApp (mkConst ``SQLInjectionEvidence.toQueryFlow) e) (mkConst ``Unit.unit)

private def mkSQLElemProp (cweConst : Name) (e : Expr) : Expr :=
  mkApp5 (mkConst cweConst [.zero, .zero, .zero])
    (mkConst ``Unit) (mkConst ``Unit) (mkConst ``Unit)
    (mkApp4 (mkConst ``CWE.QueryFlow.elements [.zero, .zero, .zero])
      (mkConst ``Unit) (mkConst ``Unit) (mkConst ``Unit)
      (mkApp (mkConst ``SQLInjectionEvidence.toQueryFlow) e))
    (mkConst ``Unit.unit)

private def mkCmdProp (cweConst : Name) (e : Expr) : Expr :=
  mkApp5 (mkConst cweConst [.zero, .zero, .zero])
    (mkConst ``Unit) (mkConst ``Unit) (mkConst ``Unit)
    (mkApp (mkConst ``CommandInjectionEvidence.toCommandFlow) e) (mkConst ``Unit.unit)

private def mkCmdElemProp (cweConst : Name) (e : Expr) : Expr :=
  mkApp5 (mkConst cweConst [.zero, .zero, .zero])
    (mkConst ``Unit) (mkConst ``Unit) (mkConst ``Unit)
    (mkApp4 (mkConst ``CWE.CommandFlow.elements [.zero, .zero, .zero])
      (mkConst ``Unit) (mkConst ``Unit) (mkConst ``Unit)
      (mkApp (mkConst ``CommandInjectionEvidence.toCommandFlow) e))
    (mkConst ``Unit.unit)

private def mkOverflowProp (e : Expr) : Expr :=
  mkApp3 (mkConst ``CWE.IntegerOverflow [.zero])
    (mkConst ``Unit) (mkApp (mkConst ``NumericEvidence.toIntCalc) e) (mkConst ``Unit.unit)

private def mkUnderflowProp (e : Expr) : Expr :=
  mkApp3 (mkConst ``CWE.IntegerUnderflow [.zero])
    (mkConst ``Unit) (mkApp (mkConst ``NumericEvidence.toIntSub) e) (mkConst ``Unit.unit)

private def mkIncorrectCalcProp (calcExpr : Expr) : Expr :=
  mkApp4 (mkConst ``CWE.IncorrectCalculation [.zero, .zero])
    (mkConst ``Unit) (mkApp (mkConst ``Option [.zero]) (mkConst ``Int))
    calcExpr (mkConst ``Unit.unit)

private def mkPathProp (cweConst : Name) (e : Expr) : Expr :=
  mkApp5 (mkConst cweConst [.zero, .zero, .zero])
    (mkConst ``Unit) (mkConst ``Unit) (mkConst ``Unit)
    (mkApp (mkConst ``PathTraversalEvidence.toPathRestriction) e) (mkConst ``Unit.unit)

private def mkIncorrectResProp (e : Expr) : Expr :=
  mkApp5 (mkConst ``CWE.IncorrectlyResolvedReference [.zero, .zero, .zero])
    (mkConst ``Unit) (mkConst ``String) (mkConst ``Unit)
    (mkApp4 (mkConst ``CWE.PathRestriction.reference [.zero, .zero, .zero])
      (mkConst ``Unit) (mkConst ``Unit) (mkConst ``Unit)
      (mkApp (mkConst ``PathTraversalEvidence.toPathRestriction) e))
    (mkConst ``Unit.unit)

private def mkHttpQueryProp (e : Expr) : Expr :=
  mkApp3 (mkConst ``CWE.UseOfHttpRequestWithSensitiveQueryString)
    (mkConst ``String) (mkConst ``String)
    (mkApp3 (mkConst ``CWE.HttpQuery.Receipt.model) (mkConst ``String) (mkConst ``String) e)

/-- All CWE specifications supported by the native in-process kernel verifier. -/
def registry : List CWESpec := [
  {
    cwe := "CWE-862"
    evidenceType := mkConst ``AuthzEvidence
    checkFn := ``checkMissingAuthz
    soundThm := ``checkMissingAuthz_sound
    propFn := mkAuthzProp ``CWE.MissingAuthorization
    encode := encodeAuthz
    lifts := [
      {
        parentCwe := "CWE-285"
        declName := `_lift_CWE_285
        requiresDecl := `_claim
        build := fun ev src =>
          (mkAuthzProp ``CWE.ImproperAuthorization ev,
           mkApp2 (mkConst ``lift_862_to_285) ev src)
      },
      {
        parentCwe := "CWE-284"
        declName := `_lift_CWE_284
        requiresDecl := `_claim
        build := fun ev src =>
          (mkAccessProp ev,
           mkAppN (mkConst ``lift_862_to_284) #[ev, src, boolRefl false, boolRefl true])
      }
    ]
  },
  {
    cwe := "CWE-863"
    evidenceType := mkConst ``AuthzEvidence
    checkFn := ``checkIncorrectAuthz
    soundThm := ``checkIncorrectAuthz_sound
    propFn := mkAuthzProp ``CWE.IncorrectAuthorization
    encode := encodeAuthz
    lifts := [
      {
        parentCwe := "CWE-285"
        declName := `_lift_CWE_285
        requiresDecl := `_claim
        build := fun ev src =>
          (mkAuthzProp ``CWE.ImproperAuthorization ev,
           mkApp2 (mkConst ``lift_863_to_285) ev src)
      },
      {
        parentCwe := "CWE-284"
        declName := `_lift_CWE_284
        requiresDecl := `_claim
        build := fun ev src =>
          let someTrue := mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``Bool) (mkConst ``Bool.true)
          let optBoolTy := mkApp (mkConst ``Option [.zero]) (mkConst ``Bool)
          let eqSomeTrue := mkApp2 (mkConst ``Eq.refl [.succ .zero]) optBoolTy someTrue
          (mkAccessProp ev,
           mkAppN (mkConst ``lift_863_to_284) #[ev, src, eqSomeTrue, boolRefl true])
      }
    ]
  },
  {
    cwe := "CWE-285"
    evidenceType := mkConst ``AuthzEvidence
    checkFn := ``checkImproperAuthz
    soundThm := ``checkImproperAuthz_sound
    propFn := mkAuthzProp ``CWE.ImproperAuthorization
    encode := encodeAuthz
    lifts := []
  },
  {
    cwe := "CWE-284"
    evidenceType := mkConst ``AuthzEvidence
    checkFn := ``checkImproperAccessControl
    soundThm := ``checkImproperAccessControl_sound
    propFn := mkAccessProp
    encode := encodeAuthz
    lifts := []
  },
  {
    cwe := "CWE-125"
    evidenceType := mkConst ``BufferEvidence
    checkFn := ``checkOOBRead
    soundThm := ``checkOOBRead_sound
    propFn := mkBufferProp ``CWE.OutOfBoundsRead
    encode := encodeBuffer
    lifts := [
      {
        parentCwe := "CWE-119"
        declName := `_lift_CWE_119
        requiresDecl := `_claim
        build := fun ev src =>
          (mkBufferProp ``CWE.ImproperBufferBounds ev,
           mkApp2 (mkConst ``lift_125_to_119) ev src)
      }
    ]
  },
  {
    cwe := "CWE-787"
    evidenceType := mkConst ``BufferEvidence
    checkFn := ``checkOOBWrite
    soundThm := ``checkOOBWrite_sound
    propFn := mkBufferProp ``CWE.OutOfBoundsWrite
    encode := encodeBuffer
    lifts := [
      {
        parentCwe := "CWE-119"
        declName := `_lift_CWE_119
        requiresDecl := `_claim
        build := fun ev src =>
          (mkBufferProp ``CWE.ImproperBufferBounds ev,
           mkApp2 (mkConst ``lift_787_to_119) ev src)
      }
    ]
  },
  {
    cwe := "CWE-119"
    evidenceType := mkConst ``BufferEvidence
    checkFn := ``checkImproperBufferBounds
    soundThm := ``checkImproperBufferBounds_sound
    propFn := mkBufferProp ``CWE.ImproperBufferBounds
    encode := encodeBuffer
    lifts := []
  },
  {
    cwe := "CWE-89"
    evidenceType := mkConst ``SQLInjectionEvidence
    checkFn := ``checkSQLInjection
    soundThm := ``checkSQLInjection_sound
    propFn := mkSQLProp ``CWE.SQLInjection
    encode := encodeSQLi
    lifts := [
      {
        parentCwe := "CWE-943"
        declName := `_lift_CWE_943
        requiresDecl := `_claim
        build := fun ev src =>
          (mkSQLProp ``CWE.QueryInjection ev,
           mkApp2 (mkConst ``lift_89_to_943) ev src)
      },
      {
        parentCwe := "CWE-74"
        declName := `_lift_CWE_74
        requiresDecl := `_lift_CWE_943
        build := fun ev src =>
          (mkSQLElemProp ``CWE.DownstreamInjection ev,
           mkApp2 (mkConst ``lift_943_to_74) ev src)
      },
      {
        parentCwe := "CWE-138"
        declName := `_lift_CWE_138
        requiresDecl := `_lift_CWE_74
        build := fun ev src =>
          (mkSQLElemProp ``CWE.ImproperSpecialElementNeutralization ev,
           mkApp2 (mkConst ``Vulnology.Adapters.SQLInjection.lift_74_to_138) ev src)
      }
    ]
  },
  {
    cwe := "CWE-78"
    evidenceType := mkConst ``CommandInjectionEvidence
    checkFn := ``checkOSCommandInjection
    soundThm := ``checkOSCommandInjection_sound
    propFn := mkCmdProp ``CWE.OSCommandInjection
    encode := encodeCmdInj
    lifts := [
      {
        parentCwe := "CWE-77"
        declName := `_lift_CWE_77
        requiresDecl := `_claim
        build := fun ev src =>
          (mkCmdProp ``CWE.CommandInjection ev,
           mkApp2 (mkConst ``lift_78_to_77) ev src)
      },
      {
        parentCwe := "CWE-74"
        declName := `_lift_CWE_74
        requiresDecl := `_lift_CWE_77
        build := fun ev src =>
          (mkCmdElemProp ``CWE.DownstreamInjection ev,
           mkApp2 (mkConst ``lift_77_to_74) ev src)
      },
      {
        parentCwe := "CWE-138"
        declName := `_lift_CWE_138
        requiresDecl := `_lift_CWE_74
        build := fun ev src =>
          (mkCmdElemProp ``CWE.ImproperSpecialElementNeutralization ev,
           mkApp2 (mkConst ``Vulnology.Adapters.CommandInjection.lift_74_to_138) ev src)
      }
    ]
  },
  {
    cwe := "CWE-77"
    evidenceType := mkConst ``CommandInjectionEvidence
    checkFn := ``checkCommandInjection
    soundThm := ``checkCommandInjection_sound
    propFn := mkCmdProp ``CWE.CommandInjection
    encode := encodeCmdInj
    lifts := [
      {
        parentCwe := "CWE-74"
        declName := `_lift_CWE_74
        requiresDecl := `_claim
        build := fun ev src =>
          (mkCmdElemProp ``CWE.DownstreamInjection ev,
           mkApp2 (mkConst ``lift_77_to_74) ev src)
      },
      {
        parentCwe := "CWE-138"
        declName := `_lift_CWE_138
        requiresDecl := `_lift_CWE_74
        build := fun ev src =>
          (mkCmdElemProp ``CWE.ImproperSpecialElementNeutralization ev,
           mkApp2 (mkConst ``Vulnology.Adapters.CommandInjection.lift_74_to_138) ev src)
      }
    ]
  },
  {
    cwe := "CWE-190"
    evidenceType := mkConst ``NumericEvidence
    checkFn := ``checkIntegerOverflow
    soundThm := ``checkIntegerOverflow_sound
    propFn := mkOverflowProp
    encode := encodeNumeric
    lifts := [
      {
        parentCwe := "CWE-682"
        declName := `_lift_CWE_682
        requiresDecl := `_claim
        build := fun ev src =>
          let calcExpr := mkApp2 (mkConst ``CWE.IntegerCalculation.calculation [.zero])
            (mkConst ``Unit) (mkApp (mkConst ``NumericEvidence.toIntCalc) ev)
          (mkIncorrectCalcProp calcExpr,
           mkApp3 (mkConst ``lift_190_to_682) ev src (boolRefl true))
      }
    ]
  },
  {
    cwe := "CWE-191"
    evidenceType := mkConst ``NumericEvidence
    checkFn := ``checkIntegerUnderflow
    soundThm := ``checkIntegerUnderflow_sound
    propFn := mkUnderflowProp
    encode := encodeNumeric
    lifts := [
      {
        parentCwe := "CWE-682"
        declName := `_lift_CWE_682
        requiresDecl := `_claim
        build := fun ev src =>
          let intCalcExpr := mkApp2 (mkConst ``CWE.IntegerSubtraction.integer [.zero])
            (mkConst ``Unit) (mkApp (mkConst ``NumericEvidence.toIntSub) ev)
          let calcExpr := mkApp2 (mkConst ``CWE.IntegerCalculation.calculation [.zero])
            (mkConst ``Unit) intCalcExpr
          (mkIncorrectCalcProp calcExpr,
           mkApp3 (mkConst ``lift_191_to_682) ev src (boolRefl true))
      }
    ]
  },
  {
    cwe := "CWE-23"
    evidenceType := mkConst ``PathTraversalEvidence
    checkFn := ``checkRelativePathTraversal
    soundThm := ``checkRelativePathTraversal_sound
    propFn := mkPathProp ``CWE.RelativePathTraversal
    encode := encodePathTraversal
    lifts := [
      {
        parentCwe := "CWE-22"
        declName := `_lift_CWE_22
        requiresDecl := `_claim
        build := fun ev src =>
          (mkPathProp ``CWE.PathTraversal ev,
           mkApp2 (mkConst ``lift_23_to_22) ev src)
      },
      {
        parentCwe := "CWE-706"
        declName := `_lift_CWE_706
        requiresDecl := `_lift_CWE_22
        build := fun ev src =>
          (mkIncorrectResProp ev,
           mkApp3 (mkConst ``lift_22_to_706) ev src (boolRefl true))
      }
    ]
  },
  {
    cwe := "CWE-36"
    evidenceType := mkConst ``PathTraversalEvidence
    checkFn := ``checkAbsolutePathTraversal
    soundThm := ``checkAbsolutePathTraversal_sound
    propFn := mkPathProp ``CWE.AbsolutePathTraversal
    encode := encodePathTraversal
    lifts := [
      {
        parentCwe := "CWE-22"
        declName := `_lift_CWE_22
        requiresDecl := `_claim
        build := fun ev src =>
          (mkPathProp ``CWE.PathTraversal ev,
           mkApp2 (mkConst ``lift_36_to_22) ev src)
      },
      {
        parentCwe := "CWE-706"
        declName := `_lift_CWE_706
        requiresDecl := `_lift_CWE_22
        build := fun ev src =>
          (mkIncorrectResProp ev,
           mkApp3 (mkConst ``lift_22_to_706) ev src (boolRefl true))
      }
    ]
  },
  {
    cwe := "CWE-22"
    evidenceType := mkConst ``PathTraversalEvidence
    checkFn := ``checkPathTraversal
    soundThm := ``checkPathTraversal_sound
    propFn := mkPathProp ``CWE.PathTraversal
    encode := encodePathTraversal
    lifts := [
      {
        parentCwe := "CWE-706"
        declName := `_lift_CWE_706
        requiresDecl := `_claim
        build := fun ev src =>
          (mkIncorrectResProp ev,
           mkApp3 (mkConst ``lift_22_to_706) ev src (boolRefl true))
      }
    ]
  },
  {
    cwe := "CWE-598"
    evidenceType := mkConst ``HttpQueryEvidence
    checkFn := ``checkHttpQuery
    soundThm := ``checkHttpQuery_sound
    propFn := mkHttpQueryProp
    encode := encodeHttpQuery
    lifts := []
  }
]

def findSpec (cwe : String) : Option CWESpec :=
  registry.find? (fun s => s.cwe == cwe)

/-! ### In-process Lean 4 C++ Kernel Verification & Axiom Audit -/

/-- Load the precompiled pure-Init adapter `.olean` environment once. -/
def loadKernelEnv (oleanDirs : List System.FilePath := []) : IO Environment := do
  let sysroot ← Lean.findSysroot
  Lean.initSearchPath sysroot oleanDirs
  let imports : Array Import := #[
    { module := `Vulnology.Core.Verify },
    { module := `Vulnology.Adapters.AccessControl },
    { module := `Vulnology.Adapters.BufferBounds },
    { module := `Vulnology.Adapters.SQLInjection },
    { module := `Vulnology.Adapters.CommandInjection },
    { module := `Vulnology.Adapters.Numeric },
    { module := `Vulnology.Adapters.PathTraversal },
    { module := `Vulnology.Adapters.HttpQuery }
  ]
  Lean.importModules imports {} (trustLevel := 0)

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
    | do
      let t1 ← IO.monoNanosNow
      return mkVerdictJson "rejected" "" [] [] [] (elapsedMs t1) (some "request missing string 'cwe'")

  let some spec := findSpec cwe
    | do
      let t1 ← IO.monoNanosNow
      return mkVerdictJson "rejected" cwe [] [] [] (elapsedMs t1) (some s!"unsupported CWE: {cwe}")

  let expect := match payload.getObjValAs? String "expect" with
    | .ok s => s
    | .error _ => "vulnerable"
  if expect != "vulnerable" && expect != "safe" then
    let t1 ← IO.monoNanosNow
    return mkVerdictJson "rejected" cwe [] [] [] (elapsedMs t1) (some s!"invalid expect value: {expect}")

  -- Step 1: Validate external source digests & byte spans once at host IO boundary
  let sources ← match ← validateSources baseDir payload with
    | .ok s => pure s
    | .error err =>
      let t1 ← IO.monoNanosNow
      return mkVerdictJson "rejected" cwe [] [] [] (elapsedMs t1) (some err)

  -- Step 2: Decode structured evidence JSON directly into a typed kernel Expr
  let evJson ← match payload.getObjVal? "evidence" with
    | .ok j => pure j
    | .error _ =>
      let t1 ← IO.monoNanosNow
      return mkVerdictJson "rejected" cwe [] [] sources (elapsedMs t1) (some "request missing 'evidence'")

  let evExpr ← match spec.encode evJson with
    | .ok e => pure e
    | .error err =>
      let t1 ← IO.monoNanosNow
      return mkVerdictJson "rejected" cwe [] [] sources (elapsedMs t1) (some err)

  -- Build predicate lambda `fun e : E => P e`, concrete prop `P ev`, and proof terms
  let predLam := Expr.lam `e spec.evidenceType (spec.propFn (Expr.bvar 0)) .default
  let targetProp := spec.propFn evExpr
  let checkConst := mkConst spec.checkFn
  let soundConst := mkConst spec.soundThm

  let proveTerm := mkAppN (mkConst ``of_check_true) #[
    spec.evidenceType, predLam, checkConst, soundConst, evExpr, boolRefl true
  ]
  let refuteProp := mkApp (mkConst ``Not) targetProp
  let refuteTerm := mkAppN (mkConst ``of_check_false) #[
    spec.evidenceType, predLam, checkConst, soundConst, evExpr, boolRefl false
  ]

  -- Step 3: Submit theorem directly to the real Lean 4 C++ kernel (`Environment.addDeclCore`)
  if expect == "safe" then
    match addKernelTheorem baseEnv `_safe refuteProp refuteTerm with
    | .ok env1 =>
      match auditDecls env1 [`_safe] with
      | .ok axioms =>
        let t1 ← IO.monoNanosNow
        return mkVerdictJson "safe" cwe [] axioms sources (elapsedMs t1)
      | .error err =>
        let t1 ← IO.monoNanosNow
        return mkVerdictJson "rejected" cwe [] [] sources (elapsedMs t1) (some err)
    | .error err =>
      let t1 ← IO.monoNanosNow
      return mkVerdictJson "overclaim_rejected" cwe [] [] sources (elapsedMs t1) (some err)

  -- Try proving `P ev` in the kernel
  match addKernelTheorem baseEnv `_claim targetProp proveTerm with
  | .ok env1 =>
    -- Automatically attempt every registered parent-CWE lift in the kernel;
    -- conditional lifts succeed iff the Lean 4 kernel accepts their premises on `ev`.
    let mut curEnv := env1
    let mut provedDecls : List Name := [`_claim]
    let mut lifted : List String := []
    for lift in spec.lifts do
      if provedDecls.contains lift.requiresDecl then
        let (liftProp, liftProof) := lift.build evExpr (mkConst lift.requiresDecl)
        match addKernelTheorem curEnv lift.declName liftProp liftProof with
        | .ok envNext =>
          curEnv := envNext
          provedDecls := provedDecls ++ [lift.declName]
          lifted := lifted ++ [lift.parentCwe]
        | .error _ =>
          -- Condition for this parent lift does not hold on `ev` (e.g. fail-closed 862 does not lift to 284)
          pure ()
    match auditDecls curEnv provedDecls with
    | .ok axioms =>
      let t1 ← IO.monoNanosNow
      return mkVerdictJson "proved" cwe lifted axioms sources (elapsedMs t1)
    | .error err =>
      let t1 ← IO.monoNanosNow
      return mkVerdictJson "rejected" cwe [] [] sources (elapsedMs t1) (some err)
  | .error claimErr =>
    -- Claim did not hold -> prove machine-checked refutation `¬ (P ev)` in the kernel
    match addKernelTheorem baseEnv `_refuted refuteProp refuteTerm with
    | .ok envRef =>
      match auditDecls envRef [`_refuted] with
      | .ok axioms =>
        let t1 ← IO.monoNanosNow
        return mkVerdictJson "refuted" cwe [] axioms sources (elapsedMs t1)
      | .error err =>
        let t1 ← IO.monoNanosNow
        return mkVerdictJson "rejected" cwe [] [] sources (elapsedMs t1) (some err)
    | .error _ =>
      let t1 ← IO.monoNanosNow
      return mkVerdictJson "rejected" cwe [] [] sources (elapsedMs t1) (some claimErr)

end Vulnology.Runner
