import Vulnology.CWE.ControlFlowBoundaries

namespace VulnologyTests.Proofs.ControlFlowBoundaries

theorem case_430_disabled_entry : (
open CWE CWE.ControlFlow.Examples in WrongHandlerAt (assignment (some (some false)) false) () () ∧ ¬ MissingHandler (assignment (some (some false)) false).toHandlerProvision () ∧ ¬ InsufficientControlFlowManagement guarded ()
) :=
@CWE.ControlFlow.Examples.optional_wrong_binding_behind_guard

theorem case_431_permitted_stop : (
open CWE CWE.ControlFlow.Examples in MissingHandlerAt (assignment (some none) true).toHandlerProvision () () ∧ ¬ DeploymentOfWrongHandler (assignment (some none) true) () ∧ ¬ InsufficientControlFlowManagement guarded ()
) :=
@CWE.ControlFlow.Examples.missing_binding_with_permitted_stop

theorem case_430_unknown_assignment : (
open CWE CWE.ControlFlow.Examples in ¬ DeploymentOfWrongHandler (assignment none true) () ∧ ¬ MissingHandler (assignment none true).toHandlerProvision ()
) :=
@CWE.ControlFlow.Examples.unknown_binding

theorem case_705_intermediate_detour : (
open CWE CWE.ControlFlow.Examples in InsufficientControlFlowManagement detour () ∧ ¬ IncorrectControlFlowScoping resume.model ()
) :=
@CWE.ControlFlow.Examples.intermediate_detour_with_correct_resume

theorem case_799_excess_incoming_stopped : (
open CWE CWE.ControlFlow.Examples in ImproperControlOfInteractionFrequency incoming () () ∧ ¬ InsufficientControlFlowManagement guarded ()
) :=
@CWE.ControlFlow.Examples.excess_arrivals_permitted_stop

end VulnologyTests.Proofs.ControlFlowBoundaries
