import VulnologyExamples.FileUploadExamples

namespace VulnologyTests.Proofs.FileUploadExamples

theorem case_646_valid_receipt : (
open CWE CWE.FileUpload CWE.FileUpload.Examples in named.relies ∧ ¬ InsufficientVerificationOfDataAuthenticity genuine ()
) :=
CWE.FileUpload.Examples.valid_name_choice

theorem case_434_no_new_control : (
open CWE CWE.FileUpload CWE.FileUpload.Examples in ∀ {S A B : Type} (t : SphereTransfer S A Unit B), (∀ g a f b, t.crossed f → t.control.provided true g a f b → t.control.provided false g a f b) → UnrestrictedUploadOfFileWithDangerousType (automatic.model true) () () () ∧ ¬ IncorrectResourceTransferBetweenSpheres t
) :=
@CWE.FileUpload.Examples.no_control

theorem case_646_reachable_names : (
open CWE CWE.FileUpload CWE.FileUpload.Examples in named.relies ∧ ¬ ({named with uploaded := false}).relies ∧ ¬ ({named with canVary := false}).relies ∧ ¬ ({named with second := named.first}).relies ∧ ¬ ({named with second := none}).relies
) :=
CWE.FileUpload.Examples.naming_boundaries

theorem case_434_admission_automatic_risk : (
open CWE CWE.FileUpload CWE.FileUpload.Examples in automatic.possible ∧ ¬ ({automatic with dangerous := some false}).possible ∧ ¬ ({automatic with admitted := false, dangerous := none}).possible ∧ ¬ ({automatic with automaticallyProcessed := false, dangerous := none}).possible
) :=
CWE.FileUpload.Examples.intake_boundaries

theorem case_434_same_file_and_environment : (
open CWE CWE.FileUpload CWE.FileUpload.Examples in ∀ e f : Bool, ¬ UnrestrictedUploadOfFileWithDangerousType FileUpload.Examples.split () e f
) :=
CWE.FileUpload.Examples.same_file_and_environment

theorem case_646_independent_peers : (
open CWE CWE.FileUpload CWE.FileUpload.Examples in (named.relies ∧ ¬ ({automatic with dangerous := some false}).possible) ∧ (automatic.possible ∧ ¬ ({named with second := named.first}).relies)
) :=
CWE.FileUpload.Examples.independent_peers

theorem case_646_harmless_display : (
open CWE CWE.FileUpload CWE.FileUpload.Examples in named.relies ∧ ¬ wrongAction named.model () () false true (⟨(),some (),"caption","chip"⟩ : DistinctionObservation Unit String) [()] (fun _ => False)
) :=
CWE.FileUpload.Examples.harmless_choice

theorem case_646_misclassified_action : (
open CWE CWE.FileUpload CWE.FileUpload.Examples in wrongAction named.model () () false true (⟨false,some true,"caption","chip"⟩ : DistinctionObservation Bool String) [false,true] (· = "caption")
) :=
CWE.FileUpload.Examples.wrong_classification

theorem case_434_correctly_identified_type : (
open CWE CWE.FileUpload CWE.FileUpload.Examples in UnrestrictedUploadOfFileWithDangerousType (automatic.model true) () () () ∧ ¬ InsufficientTypeDistinction (⟨false,some false,true,false⟩ : DistinctionObservation Bool Bool) [false,true] (· = true)
) :=
CWE.FileUpload.Examples.correctly_identified_type

end VulnologyTests.Proofs.FileUploadExamples
