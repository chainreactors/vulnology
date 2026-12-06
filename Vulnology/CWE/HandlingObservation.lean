import Vulnology.Mod.SyntaxHandling

/-! Reusable handling evidence without a special-element assumption. An
assessment is bound to the same received input, produced wire and interpretation.
Only an actual defective assessment and deviation from approved handling count. -/
namespace CWE

structure HandlingObservation (Input : Type u) (Wire : Type v) (Meaning : Type w)
    (Observation : Type z) where
  flow : MessageFlow Input Wire Meaning
  received : Input → Prop
  intended : Input → Option Meaning → Prop
  observes : Input → Wire → Option Meaning → Observation → Prop

abbrev HandlingObservation.Failure
    (m : HandlingObservation Input Wire Meaning Observation)
    (defect : Input → Observation → Prop) (input : Input) : Prop :=
  m.flow.inScope input ∧ m.received input ∧ ∃ wire outcome observation,
    m.flow.produced input wire ∧ m.flow.interpret wire outcome ∧
      m.observes input wire outcome observation ∧ defect input observation ∧ ¬ m.intended input outcome

def HandlingObservation.syntaxHandling
    (m : HandlingObservation Input Wire Meaning Observation) (defect : Input → Observation → Prop) :
    SyntaxHandling Input Wire Meaning where
  flow := m.flow
  received := m.received
  wellFormed := fun input wire => ∀ outcome observation,
    m.flow.interpret wire outcome → m.observes input wire outcome observation → ¬ defect input observation
  intended := m.intended

theorem handlingObservationFailure_implies_improperSyntacticStructureHandling
    {m : HandlingObservation Input Wire Meaning Observation} {defect input}
    (h : m.Failure defect input) : ImproperSyntacticStructureHandling (m.syntaxHandling defect) input := by
  rcases h with ⟨scope, received, wire, outcome, observation, produced, interpreted, observed, failed, changed⟩
  exact ⟨scope, received, wire, outcome, produced, interpreted,
    fun valid => valid outcome observation interpreted observed failed, changed⟩

theorem correctHandling_excludes_handlingObservationFailure
    {m : HandlingObservation Input Wire Meaning Observation} {defect input}
    (correct : ∀ wire outcome, m.flow.produced input wire → m.flow.interpret wire outcome → m.intended input outcome) :
    ¬ m.Failure defect input := by
  rintro ⟨_, _, wire, outcome, _, produced, interpreted, _, _, changed⟩
  exact changed (correct wire outcome produced interpreted)

end CWE
