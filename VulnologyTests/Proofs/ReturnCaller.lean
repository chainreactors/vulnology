import Vulnology.CWE.ReturnCaller

namespace VulnologyTests.Proofs.ReturnCaller

theorem case_253_to_573_missed_error_is_subject_to_a_required_caller_decision : (
open CWE in ∀ {C V : Type} (m : ReturnValueCheck C V)
  (required : C → V → CallerSpecification.Origin → Prop) c,
  IncorrectReturnValueCheck m c →
  (∀ v, m.returned c = some v → m.requiresCheck c v → m.exceptional c v → ∃ authority, required c v authority) →
  ImproperFollowingOfSpecificationByCaller (m.callerContract required) c
) :=
open CWE in fun _ _ _ bad obligation => ReturnValueCheck.incorrectReturn_implies_callerViolation bad obligation

end VulnologyTests.Proofs.ReturnCaller
