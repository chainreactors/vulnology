import Vulnology.CWE.CWE695LowLevelFunctionality

namespace VulnologyTests.Proofs.CWE695LowLevelFunctionality

theorem case_695_to_573_refinement : (
open CWE in ∀ {Scope Site Target : Type} [inst : DecidableEq Scope]
  [inst_1 : DecidableEq Target] {m : CodeUseSpecification.Model Scope Site Target}
  {lowLevel : ProhibitedCode.Use Scope Site Target → Prop},
  UseOfLowLevelFunctionality m lowLevel → ImproperFollowingOfSpecificationByCaller m.caller m.policy.scope
) :=
@CWE.lowLevelFunctionality_implies_callerViolation

end VulnologyTests.Proofs.CWE695LowLevelFunctionality
