import Vulnology.CWE.CWE1042StaticMemberOutsideSingleton

namespace VulnologyTests.Proofs.CWE1042StaticMemberOutsideSingleton

theorem case_1042_distinct_actions : (
open CWE CWE.SingletonClass in ∀ (targets : Nat → Nat → Prop) (owner : Nat), ¬ SingletonClass targets owner ↔ ∃ a b, targets a owner ∧ targets b owner ∧ a ≠ b
) :=
open CWE CWE.SingletonClass in fun _ _ => not_singleton_iff

theorem case_1042_open_evidence : (
open CWE CWE.SingletonClass in ∀ (e : Evidence) (p : Nat → Nat → Prop), e.Compatible p → (e.field.mutableStatic = true ↔ StaticMemberDataElementOutsideOfSingleton e.field p)
) :=
open CWE CWE.SingletonClass in fun _ _ h => Evidence.transfer _ h

theorem case_1042_singleton : (
open CWE CWE.SingletonClass in ∀ (f : MemberField Nat) (p : Nat → Nat → Prop), SingletonClass p f.owner → ¬ StaticMemberDataElementOutsideOfSingleton f p
) :=
open CWE CWE.SingletonClass in fun _ _ one claim => claim.2 one

theorem case_1042_repeated_site : (
open CWE CWE.SingletonClass in twoSites [4, 4, 4] = false ∧ twoSites [4, 4, 7] = true
) :=
open CWE CWE.SingletonClass in ⟨rfl, rfl⟩

end VulnologyTests.Proofs.CWE1042StaticMemberOutsideSingleton
