import Vulnology.CWE.CWE1042StaticMemberOutsideSingleton
import Vulnology.CWE.CWE1176InefficientCpuComputation

namespace CWE.SingletonClass

/-- A non-singleton owner imposes no ordering on the CPU costs of suitable
implementations. Both alternatives in this execution cost one unit. -/
theorem mutable_static_without_cpu_improvement :
    StaticMemberDataElementOutsideOfSingleton (⟨(), true, false⟩ : MemberField Unit)
      (fun (_ : Bool) (_ : Unit) => True) ∧
    ¬ InefficientCPUComputation (CPUComputation.comparison true true true 1 1) () false := by
  refine ⟨⟨rfl, not_of_two (first := false) (second := true) trivial trivial (by decide)⟩, ?_⟩
  rw [CPUComputation.comparison_iff]
  simp

end CWE.SingletonClass
