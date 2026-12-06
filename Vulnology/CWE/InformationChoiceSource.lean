import Vulnology.Theories.Material
import Vulnology.CWE.InformationChoiceReview
import Vulnology.Theories.PythonFunctionReceipt
import Vulnology.Theories.CheckedInput
import Vulnology.Theories.CheckedAssessment

namespace CWE.InformationChoice.Python

open PythonSource.FunctionReceipt

structure Sites where
  branch : Nat
  yes : Nat
  no : Nat
  deriving Lean.FromJson

structure Binding where
  parameter : String
  digest : String
  deriving Lean.FromJson, BEq

structure Report extends Header where
  flagSite : Nat
  whenTrue : String
  whenFalse : String
  trueSite : Nat
  falseSite : Nat
  sites : Sites
  bindings : List Binding
  choice : Bool
  trace : List Nat
  calls : List String
  returnedBy : String
  returnedDigest : String
  deriving Lean.FromJson

structure Reviewed extends Binding where
  origin : Option String
  information : Option String
  verification : Option (List String)
  trust : Option (List String)
  resistance : Option (List String)
  deriving Lean.FromJson

structure Review extends Approval where
  choice : Bool
  providers : List Reviewed
  deriving Lean.FromJson

inductive Error where
  | header (reason : PythonSource.FunctionReceipt.Error) | invalidSource | wrongChoice
  | wrongBindings | differentTrace | differentProvider | differentValue
  | unknownOrigin | unknownInformation | unknownDimension (d : Dimension) | invalidProperties | inconsistentAlias
  deriving DecidableEq

private def meaningful (s : String) := !(s.toList.all Char.isWhitespace)

private def Reviewed.check (r : Reviewed) : Except Error Provider := do
  let origin ← CheckedInput.require .unknownOrigin r.origin
  let information ← CheckedInput.require .unknownInformation r.information
  if !meaningful origin then throw .unknownOrigin
  if !meaningful information then throw .unknownInformation
  let properties (d : Dimension) (opt : Option (List String)) : Except Error (List String) := do
    let props ← CheckedInput.require (.unknownDimension d) opt
    if !props.Nodup || !props.all meaningful then throw .invalidProperties
    return props
  let v ← properties .verification r.verification
  let t ← properties .trust r.trust
  let a ← properties .resistance r.resistance
  return ⟨origin, information, v, t, a⟩

abbrev Evidence := Pair

abbrev Evidence.violation (e : Evidence) := e.meaning

private def Report.matchesSource (r : Report) (source first second flag : String) : Bool :=
  let names := [first, second]
  let ids := [(r.bodySite, "if"), (r.flagSite, flag), (r.sites.yes, "return"), (r.trueSite, r.whenTrue),
    (r.sites.no, "return"), (r.falseSite, r.whenFalse)]
  let spans := [(r.bodySite, r.flagSite, "if"), (r.flagSite, r.sites.yes, flag ++ ":"),
    (r.sites.yes, r.trueSite, "return"), (r.trueSite, r.sites.no, r.whenTrue ++ "()"),
    (r.sites.no, r.falseSite, "return")]
  r.sites.branch == r.bodySite && names.contains r.whenTrue && names.contains r.whenFalse &&
    ids.all (fun (site, name) => SourceByteSpan.identifier source site name) &&
    spans.all (fun (start, stop, code) => PythonSource.codeBetween source start stop code) &&
    PythonSource.codeToEnd source r.falseSite (r.whenFalse ++ "()")

def inspect (r : Report) (source sr rr : String) (review : Review) : Except Error Evidence := do
  (r.toHeader.check "witness-python-information-choice/1" source sr rr review.toApproval).mapError Error.header
  let [first, second, flag] := r.parameters | throw .invalidSource
  if !r.matchesSource source first second flag then throw .invalidSource
  if r.choice != review.choice then throw .wrongChoice
  let [a,b] := review.providers | throw .wrongBindings
  if r.bindings != [a.toBinding,b.toBinding] || [a.parameter,b.parameter] != [first,second] ||
      ![a.digest,b.digest].all SourceDigest.isSha256 then throw .wrongBindings
  if r.trace != [r.sites.branch, if r.choice then r.sites.yes else r.sites.no] then throw .differentTrace
  let called := if r.choice then r.whenTrue else r.whenFalse
  if r.calls != [called] || r.returnedBy != called then throw .differentProvider
  let usedFirst := called == first
  if r.returnedDigest != (if usedFirst then a.digest else b.digest) then throw .differentValue
  let p ← a.check
  let q ← b.check
  if p.origin == q.origin && p.information == q.information then
    for d in [Dimension.verification, .trust, .resistance] do
      let left := p.rating.properties d
      let right := q.rating.properties d
      if !left.all right.contains || !right.all left.contains then throw .inconsistentAlias
  return if usedFirst then ⟨p,q⟩ else ⟨q,p⟩

def assess (r source sr rr review) := (inspect r source sr rr review).map Pair.test

theorem positive_iff (r source sr rr a) : assess r source sr rr a = .ok true ↔
    ∃ e, inspect r source sr rr a = .ok e ∧ e.violation :=
  CheckedAssessment.positive_iff _ _ _ Pair.correct

theorem negative_iff (r source sr rr a) : assess r source sr rr a = .ok false ↔
    ∃ e, inspect r source sr rr a = .ok e ∧ ¬ e.violation :=
  CheckedAssessment.negative_iff _ _ _ Pair.correct

theorem error_iff (r source sr rr a why) : assess r source sr rr a = .error why ↔
    inspect r source sr rr a = .error why := CheckedAssessment.error_iff _ _ _

end CWE.InformationChoice.Python
