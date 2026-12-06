import Vulnology.CWE.NeutralizationExamples

/-! Bind a grammar assessment to the same received input, produced wire and
actual interpretation. Observations can describe absent syntax as well as
present tokens; they do not require a fabricated nonempty source occurrence.
The host approves the assessment's semantics and its source/output attribution. -/
namespace CWE

structure ObservedSpecialElements (Input : Type u) (Wire : Type v) (Meaning : Type w)
    (Observation : Type z) where
  elements : SpecialElementFlow Input Wire Meaning
  observes : Input → Wire → Option Meaning → Observation → Prop

abbrev ObservedSpecialElements.Failure
    (m : ObservedSpecialElements Input Wire Meaning Observation)
    (defect : Input → Observation → Prop) (input : Input) : Prop :=
  m.elements.flow.inScope input ∧ m.elements.received input ∧
    ∃ wire outcome observation,
      SpecialElementChange m.elements input wire outcome ∧
        m.observes input wire outcome observation ∧ defect input observation

theorem observedSpecialElementsFailure_implies_improperSpecialElementNeutralization
    {m : ObservedSpecialElements Input Wire Meaning Observation} {defect input}
    (h : m.Failure defect input) : ImproperSpecialElementNeutralization m.elements input := by
  rcases h with ⟨scope, received, wire, outcome, _, changed, _⟩
  exact ⟨scope, received, wire, outcome, changed⟩

theorem neutralizedFlow_excludes_observedSpecialElementsFailure
    {m : ObservedSpecialElements Input Wire Meaning Observation} {defect input}
    (safe : ¬ ImproperSpecialElementNeutralization m.elements input) : ¬ m.Failure defect input :=
  fun h => safe (observedSpecialElementsFailure_implies_improperSpecialElementNeutralization h)

end CWE
