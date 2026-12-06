namespace CWE.ProtectedInput

inductive Representation where
  | obfuscated | encrypted
  deriving DecidableEq

/-- One externally offered field at one use site, relative to the actor that
supplied it. The controls and their coverage refer to that same field/use. -/
structure Use (Check : Type) where
  external : Prop
  mustRemainFixed : Prop
  securityRelevant : Prop
  representations : List Representation
  reliedOn : Representation → Prop
  controls : List Check
  detectsModification : Check → Prop

end CWE.ProtectedInput

namespace CWE

def RelianceOnConcealedInputWithoutIntegrity {C : Type} (u : ProtectedInput.Use C) : Prop :=
  u.external ∧ u.mustRemainFixed ∧ u.securityRelevant ∧
    (∃ form ∈ u.representations, u.reliedOn form) ∧
    ¬ ∃ check ∈ u.controls, u.detectsModification check

namespace ProtectedInput

theorem covered {C : Type} {u : Use C} {c} (performed : c ∈ u.controls) (covers : u.detectsModification c) :
    ¬ RelianceOnConcealedInputWithoutIntegrity u := fun bad => bad.2.2.2.2 ⟨c,performed,covers⟩

/-- The extended description's detection consequence requires a complete
account of where the application could have detected a changed value. -/
theorem no_detection {C : Type} {u : Use C} {detected : Prop}
    (bad : RelianceOnConcealedInputWithoutIntegrity u)
    (complete : detected → ∃ c ∈ u.controls, u.detectsModification c) : ¬ detected :=
  fun found => bad.2.2.2.2 (complete found)


/-- The extended description's possible advantage is relative to the concrete
use, its issued value, and a decision the supplier considers preferable.
Rejected alternatives have no outcome. -/
structure DecisionUse (Value Outcome : Type) where
  issued : Value
  run : Value → Option Outcome
  detected : Value → Prop
  prefers : Outcome → Outcome → Prop

def DecisionUse.possibleAdvantage (d : DecisionUse V O) : Prop :=
  ∃ offered before after, offered ≠ d.issued ∧ d.run d.issued = some before ∧
    d.run offered = some after ∧ d.prefers after before ∧ ¬ d.detected offered

theorem alternative_outcome {C V O : Type} {u : Use C} {d : DecisionUse V O} {offered before after}
    (bad : RelianceOnConcealedInputWithoutIntegrity u) (changed : offered ≠ d.issued)
    (baseline : d.run d.issued = some before) (accepted : d.run offered = some after)
    (preferred : d.prefers after before)
    (complete : d.detected offered → ∃ c ∈ u.controls, u.detectsModification c) :
    d.possibleAdvantage :=
  ⟨offered,before,after,changed,baseline,accepted,preferred,no_detection bad complete⟩

theorem no_alternative {d : DecisionUse V O} (onlyIssued : ∀ v o, d.run v = some o → v = d.issued) :
    ¬ d.possibleAdvantage := by
  rintro ⟨v,_,after,changed,_,accepted,_,_⟩
  exact changed (onlyIssued v after accepted)

end ProtectedInput
end CWE
