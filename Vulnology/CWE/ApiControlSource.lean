import Vulnology.Theories.Material
import Vulnology.CWE.ApiControlContract
import Vulnology.Theories.DirectCallSource
import Vulnology.Theories.SourceInspectionRule
import Vulnology.Theories.SourceDigest

namespace CWE.APIControlSource

open DirectCallSource

structure Terms where
  standard : String
  edition : String
  entry : String
  parameter : String
  control : Bool
  value : String
  atValue : APIBehavior
  otherwise : APIBehavior
  deriving Lean.FromJson

private def token : APIBehavior → String
  | .defined => "defined"
  | .definedError => "defined-error"
  | .unspecified => "unspecified"
  | .implementationDefined => "implementation-defined"
  | .undefined => "undefined"

/-- Exact grammar of the reviewed two-clause contract. Both clauses cover the
whole typed domain and independent additional conditions cannot be discarded. -/
def Terms.text (d : Terms) : String := String.intercalate "\n" [
  "control-parameter-contract/1", "standard=" ++ d.standard, "edition=" ++ d.edition,
  "entry=" ++ d.entry, "parameter=" ++ d.parameter, "role=" ++ (if d.control then "control" else "data"),
  "value=" ++ d.value, "at-value=" ++ token d.atValue, "at-every-other-value=" ++ token d.otherwise, ""]

structure Materials where
  report : Report
  document : String
  documentRevision : String

structure Review where
  scope : SourcePolicy.Scope
  reportRevision : String
  documentRevision : String
  calleeSite : Nat
  parameterSite : Nat
  terms : Option Terms
  deriving Lean.FromJson

inductive Error where
  | source (reason : DirectCallSource.Error)
  | differentSource | differentReport | differentDocument | unknownTerms | unsupportedDocument
  | wrongCallee | wrongParameter | invalidDesignatedValue | parameterOperand
  deriving DecidableEq

private def designated (kind : ValueType) (text : String) : Except Error Term := do
  match kind with
  | .boolean =>
    match text with
    | "true" => return .boolean true
    | "false" => return .boolean false
    | _ => throw .invalidDesignatedValue
  | .integer | .number =>
    let n ← CheckedInput.require .invalidDesignatedValue (Decimal.parseNatural text.toList)
    if toString n != text || n > 2147483647 then throw .invalidDesignatedValue
    return .number n

structure Evidence where
  terms : Terms
  expected : Term
  operand : Term

/-- The two classes are equality with the designated value and its complement.
Both are occupied for every supported compiler type. The contract explicitly
covers the entire complement, including values outside the source literal grammar. -/
def Evidence.model (e : Evidence) : APIControl Bool :=
  APIControl.twoClause true e.terms.control (fun _ => True) e.terms.atValue e.terms.otherwise

abbrev Evidence.condition (e : Evidence) := UndefinedBehaviorForInputToAPI e.model

theorem Evidence.condition_iff (e : Evidence) :
    e.condition ↔ e.terms.control = true ∧ e.terms.otherwise = .undefined :=
  APIControl.twoClause_condition_iff _ _ _ _ _ trivial ⟨false, trivial, by decide⟩

theorem Evidence.full_domain_iff [DecidableEq V] (e : Evidence) (value : V) (domain : V → Prop)
    (valid : domain value) (alternative : ∃ x, domain x ∧ x ≠ value) :
    e.condition ↔ UndefinedBehaviorForInputToAPI
      (APIControl.twoClause value e.terms.control domain e.terms.atValue e.terms.otherwise) :=
  e.condition_iff.trans (APIControl.twoClause_condition_iff _ _ _ _ _ valid alternative).symm

instance (e : Evidence) : Decidable e.condition := decidable_of_iff _ e.condition_iff.symm

def inspect (m : Materials) (source sr rr : String) (a : Review) : Except Error Evidence := do
  if !SourceDigest.isSha256 sr || a.scope.revision != sr then throw .differentSource
  if !SourceDigest.isSha256 rr || a.reportRevision != rr then throw .differentReport
  if !SourceDigest.isSha256 m.documentRevision || a.documentRevision != m.documentRevision then throw .differentDocument
  let observed ← (m.report.read a.scope source).mapError Error.source
  let d ← CheckedInput.require .unknownTerms a.terms
  let name := fun (s : String) => !s.isEmpty && s.toList.all (fun c => c.isAlphanum || c == '-' || c == '.')
  if !name d.standard || !name d.edition || d.text != m.document then throw .unsupportedDocument
  let callee := observed.report.callee
  if callee.name != d.entry || callee.site != a.calleeSite then throw .wrongCallee
  let index ← CheckedInput.require .wrongParameter ((callee.parameters.map (·.name)).idxOf? d.parameter)
  let p ← CheckedInput.require .wrongParameter callee.parameters[index]?
  if p.site != a.parameterSite then throw .wrongParameter
  let kind ← CheckedInput.require .wrongParameter observed.calleeTypes[index]?
  let arg ← CheckedInput.require .wrongParameter observed.arguments[index]?
  return ⟨d, ← designated kind d.value, arg⟩

def contract : SourceInspection.Rule Materials Review Error Evidence where
  inspect := inspect
  meaning := Evidence.condition
  decideMeaning _ := inferInstance

/-- The compiler bound a literal at this call site. Its mismatch is conditional
on entering the call; a parameter binding does not establish its dynamic value. -/
def Evidence.literalOutside (e : Evidence) : Prop := e.condition ∧ e.operand ≠ e.expected

instance (e : Evidence) : Decidable e.literalOutside := by unfold Evidence.literalOutside; infer_instance

def literal : SourceInspection.Rule Materials Review Error Evidence where
  meaning := Evidence.literalOutside
  decideMeaning _ := inferInstance
  inspect m source sr rr a := do
    let e ← inspect m source sr rr a
    if let .parameter _ := e.operand then throw .parameterOperand
    return e

end CWE.APIControlSource
