import Vulnology.CWE.StartupRecoveryBoundaries

namespace VulnologyTests.Proofs.StartupRecoveryBoundaries

theorem case_455_permitted_strong_choice : (
open CWE CWE.StartupRecoveryExamples in NonExitOnFailedInitialization unchanged () ∧ ¬ NotFailingSecurely (options [false, true]).model ()
) :=
@CWE.StartupRecoveryExamples.secure_choice_permitted

theorem case_455_repaired_then_continued : (
open CWE CWE.StartupRecoveryExamples in ¬ NonExitOnFailedInitialization (StartupFailure.observed true true (.continued [()])) ()
) :=
@CWE.StartupRecoveryExamples.repaired_then_continued

theorem case_455_correct_resume_location : (
open CWE CWE.StartupRecoveryExamples in NonExitOnFailedInitialization unchanged () ∧ ¬ IncorrectControlFlowScoping sameDestination.model ()
) :=
@CWE.StartupRecoveryExamples.valid_location_after_ignored_error

theorem case_455_resource_satisfies_contract : (
open CWE CWE.StartupRecoveryExamples in ∀ {R T : Type} {i : ResourceInitialization R T} {r t}, (¬ i.violatesContract r t) → NonExitOnFailedInitialization unchanged () ∧ ¬ ImproperInitialization i r t
) :=
@CWE.StartupRecoveryExamples.satisfied_resource_contract

theorem case_636_implementation_handles_securely : (
open CWE CWE.StartupRecoveryExamples in NotFailingSecurely (options [false]).model () ∧ ¬ ImproperExceptionalConditionHandling protectedResponse ()
) :=
@CWE.StartupRecoveryExamples.implementation_overrides_weak_design

theorem case_636_no_established_rule : (
open CWE CWE.StartupRecoveryExamples in ∀ {A S E : Type} {assessment : Conventions.Assessment A S E} {established : Conventions.Rule A S E → Prop}, (∀ rule ∈ assessment.approved, ¬ established rule) → NotFailingSecurely (options [false]).model () ∧ ¬ ViolationOfSecureDesignPrinciples assessment established
) :=
@CWE.StartupRecoveryExamples.unselected_principle

end VulnologyTests.Proofs.StartupRecoveryBoundaries
