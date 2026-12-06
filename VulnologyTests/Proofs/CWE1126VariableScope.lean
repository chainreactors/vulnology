import Vulnology.CWE.CWE1126VariableScope

namespace VulnologyTests.Proofs.CWE1126VariableScope

theorem case_1126_nested_uses : (
open CWE in DeclarationOfVariableWithUnnecessarilyWideScope (⟨0, [0,1], [1,1]⟩ : VariableScope Nat Nat) (fun outer inner => decide (outer ≤ inner)) (fun s site => s == 0 || s == site)
) :=
by decide

theorem case_1126_sibling_scopes : (
open CWE in ¬ DeclarationOfVariableWithUnnecessarilyWideScope (⟨0, [0,1,2], [1,2]⟩ : VariableScope Nat Nat) (fun outer inner => decide (outer ≤ inner)) (fun s site => s == 0 || s == site)
) :=
by decide

theorem case_1126_declared_scope_only : (
open CWE in ¬ DeclarationOfVariableWithUnnecessarilyWideScope (⟨0, [0], [0]⟩ : VariableScope Nat Nat) (fun outer inner => decide (outer ≤ inner)) (fun s site => s == 0 || s == site)
) :=
by decide

theorem case_1126_unused : (
open CWE in ¬ DeclarationOfVariableWithUnnecessarilyWideScope (⟨0, [0,1], []⟩ : VariableScope Nat Nat) (fun outer inner => decide (outer ≤ inner)) (fun s site => s == 0 || s == site)
) :=
by decide

theorem case_1126_outside_use_for_each_candidate : (
open CWE in ∀ (v : VariableScope Nat Nat) (encloses containsSite : Nat → Nat → Bool), (∀ s ∈ v.scopes, s ≠ v.declared → encloses v.declared s = true → ∃ site ∈ v.uses, containsSite s site = false) → ¬ DeclarationOfVariableWithUnnecessarilyWideScope v encloses containsSite
) :=
CWE.VariableScope.excluded_by_uses

end VulnologyTests.Proofs.CWE1126VariableScope
