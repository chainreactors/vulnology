import Vulnology.CWE.OutcomeReporting

/-! CWE-393, Base. An inaccurate status is actually consumed and leads to an
incorrect behavior, while a truthful status under the SAME consumer semantics
would produce intended behavior. A wrong status without behavioral effect is
distinct, as is a consumer bug following a truthful status. -/
namespace CWE

abbrev WrongStatusCode (m : OutcomeReporting Call Result Status Behavior) (call : Call) : Prop :=
  m.inScope call ∧ ∃ result status behavior corrected,
    m.executed call result ∧ m.reported call result status ∧ ¬ m.accurate call result status ∧
      m.consumed call status behavior ∧ behavior = m.response call status ∧
        ¬ m.intended call result behavior ∧ m.accurate call result corrected ∧
          m.intended call result (m.response call corrected)

theorem accurateReports_exclude_wrongStatusCode
    {m : OutcomeReporting Call Result Status Behavior} {call}
    (accurate : ∀ result status, m.executed call result → m.reported call result status →
      m.accurate call result status) : ¬ WrongStatusCode m call := by
  rintro ⟨_, result, status, _, _, executed, reported, wrong, _⟩
  exact wrong (accurate result status executed reported)

theorem wrongStatusCode_requires_actual_consumption
    {m : OutcomeReporting Call Result Status Behavior} {call}
    (h : WrongStatusCode m call) : ∃ status behavior, m.consumed call status behavior := by
  rcases h with ⟨_, _, status, behavior, _, _, _, _, consumed, _⟩
  exact ⟨status, behavior, consumed⟩

end CWE
