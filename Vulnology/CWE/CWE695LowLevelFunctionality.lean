import Vulnology.CWE.CodeUseSpecification

namespace CWE

/-- Low-level status is relative to the independently established governing
framework/specification and use. Neither naming, potential danger, successful
execution nor a prohibition on another identity establishes this weakness. -/
def UseOfLowLevelFunctionality {Scope Site Target : Type} [DecidableEq Scope] [DecidableEq Target]
    (m : CodeUseSpecification.Model Scope Site Target)
    (lowLevel : ProhibitedCode.Use Scope Site Target → Prop) : Prop :=
  ∃ usage ∈ m.uses, m.required usage ∧ lowLevel usage ∧ m.policy.decision usage = .ok .prohibited

theorem lowLevelFunctionality_implies_requiredCodeViolation
    {Scope Site Target : Type} [DecidableEq Scope] [DecidableEq Target]
    {m : CodeUseSpecification.Model Scope Site Target} {lowLevel}
    (wrong : UseOfLowLevelFunctionality m lowLevel) : m.Violation := by
  rcases wrong with ⟨usage, member, required, _, prohibited⟩
  exact ⟨usage, member, required, prohibited⟩

theorem lowLevelFunctionality_implies_callerViolation
    {Scope Site Target : Type} [DecidableEq Scope] [DecidableEq Target]
    {m : CodeUseSpecification.Model Scope Site Target} {lowLevel}
    (wrong : UseOfLowLevelFunctionality m lowLevel) :
    ImproperFollowingOfSpecificationByCaller m.caller m.policy.scope :=
  (CodeUseSpecification.violation_iff_caller m).mp (lowLevelFunctionality_implies_requiredCodeViolation wrong)

end CWE
