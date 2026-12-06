import Vulnology.CWE.FileOperandReference

namespace VulnologyTests.Proofs.FileOperandReference

theorem case_73_selected_descriptor_to_610 : (
open CWE in ∀ (m : FileOperandControl Unit Bool Nat) (n : String) (x : Nat), m.ControlAt () false true → m.operand true = some n → m.reference.supplied true n → m.reference.resolves true n x → m.reference.uses true n x → ¬ m.reference.intended true x → ExternalControlOfFileNameOrPath m ∧ ExternallyControlledReferenceToAnotherSphere m.subject true
) :=
fun _ _ _ control selected supplied resolved used outside => CWE.FileOperandControl.another_sphere control selected supplied resolved used outside

theorem case_73_distinct_operands_inside_review : (
open CWE in ∀ (m : FileOperandControl Unit Bool Nat), ExternalControlOfFileNameOrPath m → (∀ c n x, m.reference.uses c n x → m.reference.intended c x) → ExternalControlOfFileNameOrPath m ∧ ∀ c, ¬ ExternallyControlledReferenceToAnotherSphere m.subject c
) :=
fun _ control inside => CWE.FileOperandControl.contained_files control inside

end VulnologyTests.Proofs.FileOperandReference
