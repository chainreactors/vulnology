import Vulnology.CWE.MemoryReservation

namespace VulnologyTests.Proofs.MemoryReservation

theorem case_789_size_independent : (
open CWE in ∀ {B : Type} (size : Nat) (outside : Prop) (fixed : List (B × Nat)) (completed : Option (B × Nat)) (target : B) (maximum : Nat), ¬ MemoryAllocationWithExcessiveSizeValue (MemorySizeInput.reservation size outside (fun _ => fixed) completed) () target maximum
) :=
fun size outside fixed completed target maximum => CWE.MemorySizeInput.constant size outside fixed completed target maximum

end VulnologyTests.Proofs.MemoryReservation
