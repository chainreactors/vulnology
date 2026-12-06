import Vulnology.CWE.AdversarialRecognition

namespace VulnologyTests.Proofs.AdversarialRecognition

theorem case_1039_admitted_misrecognition : (
open CWE CWE.AdversarialRecognition in (⟨true,true,some false,false⟩ : Sample).finding
) :=
by decide

theorem case_1039_correct_recognition : (
open CWE CWE.AdversarialRecognition in ¬ (⟨true,true,some true,false⟩ : Sample).finding
) :=
by decide

theorem case_1039_unperturbed_error : (
open CWE CWE.AdversarialRecognition in ¬ (⟨true,false,some false,false⟩ : Sample).finding
) :=
by decide

theorem case_1039_advisory_recognition : (
open CWE CWE.AdversarialRecognition in ¬ (⟨false,true,some false,false⟩ : Sample).finding
) :=
by decide

theorem case_1039_escalated : (
open CWE CWE.AdversarialRecognition in IncorrectComparison escalated.model.comparison () ∧ ¬ escalated.finding
) :=
CWE.AdversarialRecognition.escalated_misrecognition

theorem case_1039_abstained : (
open CWE CWE.AdversarialRecognition in ProtectionMechanismFailure abstained.model.protection () () ∧ ¬ abstained.finding
) :=
CWE.AdversarialRecognition.abstained_recognition

theorem case_1039_to_697 : (
open CWE CWE.AdversarialRecognition in ∀ {I C : Type} {m : Model I C} {x : I}, InadequateAdversarialPerturbationHandling m x → IncorrectComparison m.comparison x
) :=
CWE.AdversarialRecognition.to_697

theorem case_1039_to_693 : (
open CWE CWE.AdversarialRecognition in ∀ {I C : Type} {m : Model I C} {x : I}, InadequateAdversarialPerturbationHandling m x → ProtectionMechanismFailure m.protection x ()
) :=
CWE.AdversarialRecognition.to_693

end VulnologyTests.Proofs.AdversarialRecognition
