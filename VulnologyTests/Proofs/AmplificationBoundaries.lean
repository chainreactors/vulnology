import Vulnology.CWE.AmplificationBoundaries

namespace VulnologyTests.Proofs.AmplificationBoundaries

theorem case_408_paid_operation_boundary : (
open CWE in open AmplificationExamples in EarlyAmplification admission ∧ ¬ AsymmetricResourceConsumption (ResourceExchange.metered ((), ()) output 2 3 True False)
) :=
CWE.AmplificationExamples.early_with_equivalent_investment

theorem case_408_missing_second_behavior : (
open CWE in open AmplificationExamples in EarlyAmplification admission ∧ ¬ IncorrectBehaviorOrder oneBehavior
) :=
CWE.AmplificationExamples.early_without_two_behaviors

theorem case_408_performed_late_clearance : (
open CWE in open AmplificationExamples in EarlyAmplification late ∧ IncorrectBehaviorOrder lateOrder
) :=
CWE.AmplificationExamples.completed_late_clearance

theorem case_405_output_within_controlled_pool : (
open CWE in open AmplificationExamples in ∀ {S E : Type} (c : LimitedResourceControl S E Unit), (∀ s, c.protocol.controlled s ()) → AsymmetricResourceConsumption (ResourceExchange.metered () output 2 1 True False) ∧ ¬ ImproperLimitedResourceControl c
) :=
@CWE.AmplificationExamples.output_with_controlled_pool

theorem case_405_joint_output_window : (
open CWE in open AmplificationExamples in (¬ AsymmetricResourceConsumption (ResourceExchange.metered () output 5 1 True False)) ∧ (∀ joint : Prop, AsymmetricResourceConsumption (ResourceExchange.window () () .produced [output,output] ResourceImpact.amount (fun _ => 1) 5 joint False) ↔ joint)
) :=
CWE.AmplificationExamples.window_exceeds_individually_permitted_output

theorem case_405_authority_protects_unpaid_output : (
open CWE in open AmplificationExamples in ¬ AsymmetricResourceConsumption (ResourceExchange.metered () output 2 0 True True)
) :=
CWE.AmplificationExamples.authorization_covers_unpaid_output

end VulnologyTests.Proofs.AmplificationBoundaries
