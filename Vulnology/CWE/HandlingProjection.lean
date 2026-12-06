import Vulnology.CWE.HandlingObservation

/-! Preserve actual handling evidence when projecting a richer observation. -/
namespace CWE

def HandlingObservation.project
    (m : HandlingObservation Input Wire Meaning Observation) (projection : Observation → Projected) :
    HandlingObservation Input Wire Meaning Projected where
  flow := m.flow
  received := m.received
  intended := m.intended
  observes := fun input wire outcome projected =>
    ∃ observation, m.observes input wire outcome observation ∧ projected = projection observation

theorem handlingObservation_project_failure_iff
    {m : HandlingObservation Input Wire Meaning Observation} {projection : Observation → Projected}
    {defect : Input → Projected → Prop} {input} :
    (m.project projection).Failure defect input ↔
      m.Failure (fun input observation => defect input (projection observation)) input := by
  constructor
  · rintro ⟨scope, received, wire, outcome, _, produced, interpreted,
      ⟨observation, observed, rfl⟩, failed, changed⟩
    exact ⟨scope, received, wire, outcome, observation, produced, interpreted, observed, failed, changed⟩
  · rintro ⟨scope, received, wire, outcome, observation, produced, interpreted, observed, failed, changed⟩
    exact ⟨scope, received, wire, outcome, projection observation, produced, interpreted,
      ⟨observation, observed, rfl⟩, failed, changed⟩

end CWE
