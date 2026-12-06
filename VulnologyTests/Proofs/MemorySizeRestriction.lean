import Vulnology.CWE.MemorySizeRestriction

namespace VulnologyTests.Proofs.MemorySizeRestriction

theorem case_789_to_770 : (
open CWE in ∀ {C A B S E Site D V : Type} {m : MemorySizeInput C A B} {call : C} {resource : B} {bound : Nat} {p : AllocationRestriction S E B A Site D V} {before after : S} {event : E} {history : List E} {site : Site} {dim : D}
   , MemoryAllocationWithExcessiveSizeValue m call resource bound → TransitionSystem.Runs p.control.protocol.step p.control.initial history before → p.control.protocol.step before event after → p.control.allocation before event after resource → p.control.limited resource → p.reusable resource → p.control.protocol.inScope after resource → (∀ actor size bytes, m.supplied call actor size → m.untrusted call actor →
      m.operandFrom call size resource bytes → m.obtained call resource bytes →
      p.allocatesFor before event after resource actor site ∧ p.required site actor resource dim bound ∧
      ∃ v, p.supported site actor resource dim v ∧ p.permits before event after dim v ∧ p.quantity v dim = bytes) → AllocationWithoutIntendedLimits p
) :=
fun bad prior step allocation limited reusable scope aligned => CWE.MemorySizeInput.to_allocation_limit bad prior step allocation limited reusable scope aligned

theorem case_789_separate_limit : (
open CWE in ∀ {C A B S E Site D V : Type} {m : MemorySizeInput C A B} {call : C} {resource : B} {bound : Nat} {p : AllocationRestriction S E B A Site D V}, MemoryAllocationWithExcessiveSizeValue m call resource bound → (∀ s a r d n, ¬ p.required s a r d n) → MemoryAllocationWithExcessiveSizeValue m call resource bound ∧ ¬ AllocationWithoutIntendedLimits p
) :=
fun bad unrestricted => CWE.MemorySizeInput.independent_limit bad unrestricted

end VulnologyTests.Proofs.MemorySizeRestriction
