import Vulnology.CWE.ExcessiveMemorySize

namespace VulnologyTests.Proofs.ExcessiveMemorySize

theorem case_789_within_limit : (
open CWE in ∀ {C A B : Type} {m : MemorySizeInput C A B} {c : C} {b : B} {maximum : Nat}, (∀ actor size bytes, m.supplied c actor size → m.untrusted c actor → m.operandFrom c size b bytes → m.obtained c b bytes → bytes ≤ maximum) → ¬ MemoryAllocationWithExcessiveSizeValue m c b maximum
) :=
fun bounded => CWE.MemorySizeInput.within_limit bounded

theorem case_789_failed_allocation : (
open CWE in ∀ {C A B : Type} {m : MemorySizeInput C A B} {c : C} {b : B} , (∀ bytes, ¬ m.obtained c b bytes) → ∀ maximum, ¬ MemoryAllocationWithExcessiveSizeValue m c b maximum
) :=
fun failed maximum => CWE.MemorySizeInput.failed failed maximum

end VulnologyTests.Proofs.ExcessiveMemorySize
