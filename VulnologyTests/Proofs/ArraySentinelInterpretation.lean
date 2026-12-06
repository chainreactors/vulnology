import Vulnology.Mod.ArraySentinelInterpretation

namespace VulnologyTests.Proofs.ArraySentinelInterpretation

theorem case_463_zero_slot_edit : (
open CWE CWE.ArraySentinel in ∀ (r : Report) (p : Policy), r.after = r.before.set r.position r.octet → (DeletionOfDataStructureSentinel (r.edit p) () ↔ (r.position ∈ p.markerSlots ∧ p.preserveSentinels = true) ∧ r.before[r.position]? = some 0 ∧ r.after[r.position]? ≠ some 0)
) :=
CWE.ArraySentinel.removal_iff

theorem case_464_zero_slot_edit : (
open CWE CWE.ArraySentinel in ∀ (r : Report) (p : Policy), r.after = r.before.set r.position r.octet → (AdditionOfDataStructureSentinel (r.edit p) () ↔ (r.position ∈ p.markerSlots ∧ p.forbidNewSentinels = true) ∧ r.before[r.position]? ≠ some 0 ∧ r.after[r.position]? = some 0)
) :=
CWE.ArraySentinel.addition_iff

end VulnologyTests.Proofs.ArraySentinelInterpretation
