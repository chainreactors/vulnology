import Vulnology.CWE.ObservedSpecialElements

/-! Project an approved parser assessment while preserving the same input,
wire and outcome. A projection cannot substitute an unrelated observation. -/
namespace CWE

def ObservedSpecialElements.project
    (m : ObservedSpecialElements Input Wire Meaning Observation) (projection : Observation → Projected) :
    ObservedSpecialElements Input Wire Meaning Projected where
  elements := m.elements
  observes := fun input wire outcome projected =>
    ∃ observation, m.observes input wire outcome observation ∧ projected = projection observation

theorem observedSpecialElements_project_failure_iff
    {m : ObservedSpecialElements Input Wire Meaning Observation} {projection : Observation → Projected}
    {defect : Input → Projected → Prop} {input} :
    (m.project projection).Failure defect input ↔
      m.Failure (fun input observation => defect input (projection observation)) input := by
  constructor
  · rintro ⟨scope, received, wire, outcome, _, changed, ⟨observation, observed, rfl⟩, failed⟩
    exact ⟨scope, received, wire, outcome, observation, changed, observed, failed⟩
  · rintro ⟨scope, received, wire, outcome, observation, changed, observed, failed⟩
    exact ⟨scope, received, wire, outcome, projection observation, changed,
      ⟨observation, observed, rfl⟩, failed⟩

end CWE
