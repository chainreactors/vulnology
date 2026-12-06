import Vulnology.CWE.StaticMemberMultiplicity

namespace VulnologyTests.Proofs.StaticMemberMultiplicity

theorem case_1042_complete_site_check : (
open CWE CWE.SingletonClass in ∀ sites : List Nat, twoSites sites = true ↔ ∃ a ∈ sites, ∃ b ∈ sites, a ≠ b
) :=
open CWE CWE.SingletonClass in fun _ => twoSites_iff

theorem case_1042_insufficient_underdetermines : (
open CWE CWE.SingletonClass in ∀ (f : MemberField Nat) (sites : List Nat), f.mutableStatic = true → twoSites sites = false → ∃ yes no : Nat → Nat → Prop, (∀ s ∈ sites, yes s f.owner ∧ no s f.owner) ∧ StaticMemberDataElementOutsideOfSingleton f yes ∧ ¬ StaticMemberDataElementOutsideOfSingleton f no
) :=
open CWE CWE.SingletonClass in insufficient_underdetermines

end VulnologyTests.Proofs.StaticMemberMultiplicity
