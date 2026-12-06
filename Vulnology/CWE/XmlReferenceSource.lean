import Vulnology.Theories.Material
import Vulnology.CWE.XmlReferences
import Vulnology.CWE.DtdIntakeSource

namespace CWE.XmlReferences.Source

inductive Sample where | plain | internalSubset | localDeclaration | externalSubset deriving DecidableEq, Lean.FromJson
inductive Contract where | permittedInternal | forbidDTD deriving DecidableEq, Lean.FromJson

structure Review extends DtdIntake.Review where
  selected : Option Sample
  outputBoundary : Option String
  contract : Option Contract
  deriving Lean.FromJson

inductive Error where
  | intake (reason : DtdIntake.Error) | missingSample | differentSample | duplicateSample | unknownBoundary | differentBoundary | unknownContract
  deriving DecidableEq

structure Bound where
  sample : Sample
  parsed : Bool

/-- Only the fixture's named input and product return are bound here.
Independent origins, URI-control facts and target permissions remain arbitrary. -/
def Bound.apply (b : Bound) (facts : Observation) : Observation :=
  {facts with
    dtdReference := b.sample == .externalSubset
    dtdAdmission := if b.parsed then facts.dtdAdmission else none
    output := if b.parsed then .completion else .denied}

def Bound.dtdPossible (b : Bound) := ∃ facts, (b.apply facts).dtd

theorem Bound.dtd_iff (b : Bound) : b.dtdPossible ↔ b.sample = .externalSubset ∧ b.parsed = true := by
  constructor
  · rintro ⟨facts,bad⟩
    obtain ⟨external,admitted⟩ := ((b.apply facts).dtd_iff).mp bad
    have sample : b.sample = .externalSubset := by simpa [apply] using external
    refine ⟨sample,?_⟩
    cases parsed : b.parsed <;> simp_all [apply]
  · rintro ⟨external,parsed⟩
    let facts : Observation := ⟨true,some .other,false,false,none,none,.completion,true,[]⟩
    exact ⟨facts,((b.apply facts).dtd_iff).mpr (by simp [apply,external,parsed,facts])⟩

def Bound.entityPossible (b : Bound) := ∃ facts, (b.apply facts).entity

theorem Bound.no_entity_document (b : Bound) : ¬ b.entityPossible := by
  rintro ⟨facts,bad⟩
  obtain ⟨_,_,_,_,_,⟨_,_,_,_,_,⟨output,rfl⟩,_⟩⟩ := bad
  cases parsed : b.parsed <;> simp [Observation.model,apply,parsed] at output

def Bound.dtdInProhibitedMessage (b : Bound) (c : Contract) :=
  c = .forbidDTD ∧ b.sample ≠ .plain ∧ b.parsed = true

instance (b : Bound) (c : Contract) : Decidable (b.dtdInProhibitedMessage c) := by
  unfold Bound.dtdInProhibitedMessage; infer_instance

private def events : Sample → List String
  | .plain => [] | .internalSubset => ["internal-doctype"]
  | .localDeclaration => ["internal-doctype","entity"] | .externalSubset => ["external-subset"]

private def bindSample (r : DtdIntake.Report) (src sr rr : String) (a : Review) : Except Error Bound := do
  let admitted ← (DtdIntake.inspect r src sr rr a.toReview).mapError Error.intake
  let sample ← CheckedInput.require .missingSample a.selected
  let trial ← CheckedInput.lookupUnique .differentSample .duplicateSample (events sample)
    (admitted.trials.map fun t => (t.events,t))
  return ⟨sample,trial.result == "parsed"⟩

def dtdRule : SourceInspection.Rule DtdIntake.Report Review Error Bound where
  inspect := bindSample
  meaning := Bound.dtdPossible
  decideMeaning b := decidable_of_iff _ b.dtd_iff.symm

def entityRule : SourceInspection.Rule DtdIntake.Report Review Error Bound where
  inspect r src sr rr a := do
    let b ← bindSample r src sr rr a
    if (← CheckedInput.require .unknownBoundary a.outputBoundary) != "parser return value" then throw .differentBoundary
    return b
  meaning := Bound.entityPossible
  decideMeaning b := isFalse b.no_entity_document

def contractRule : SourceInspection.Rule DtdIntake.Report Review Error (Bound × Contract) where
  inspect r src sr rr a := do
    let b ← bindSample r src sr rr a
    return (b,← CheckedInput.require .unknownContract a.contract)
  meaning pair := pair.1.dtdInProhibitedMessage pair.2
  decideMeaning _ := inferInstance

end CWE.XmlReferences.Source
