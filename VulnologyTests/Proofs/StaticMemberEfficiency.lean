import Vulnology.CWE.StaticMemberEfficiency

namespace VulnologyTests.Proofs.StaticMemberEfficiency

theorem case_1042_without_1176 : (
open CWE CWE.SingletonClass in StaticMemberDataElementOutsideOfSingleton (⟨(), true, false⟩ : MemberField Unit) (fun (_ : Bool) (_ : Unit) => True) ∧ ¬ InefficientCPUComputation (CPUComputation.comparison true true true 1 1) () false
) :=
open CWE CWE.SingletonClass in mutable_static_without_cpu_improvement

theorem case_1042_repeated_static_work : (
open CWE in ∀ {C A : Type} (field : MemberField C) (targets : A → C → Prop)
    (baseCost : Nat) (repeatedWork : A → A → Nat) (ran feasible meets : A → A → Bool),
    StaticMemberDataElementOutsideOfSingleton field targets →
    (∀ a b, targets a field.owner → targets b field.owner → a ≠ b →
      ran a b = true ∧ feasible a b = true ∧ meets a b = true ∧ 0 < repeatedWork a b) →
    ∃ a b, targets a field.owner ∧ targets b field.owner ∧ a ≠ b ∧
      InefficientCPUComputation (CPUComputation.comparison (ran a b) (feasible a b) (meets a b)
        (baseCost + repeatedWork a b) baseCost) () false
) :=
open CWE in fun field targets cost repeated ran feasible meets weak measured => by
    obtain ⟨a,b,first,second,distinct⟩ := SingletonClass.not_singleton_iff.mp weak.2
    obtain ⟨performed,available,suitable,work⟩ := measured a b first second distinct
    exact ⟨a,b,first,second,distinct,(CPUComputation.comparison_iff ..).mpr
      ⟨performed,available,suitable,Nat.lt_add_of_pos_right work⟩⟩

end VulnologyTests.Proofs.StaticMemberEfficiency
