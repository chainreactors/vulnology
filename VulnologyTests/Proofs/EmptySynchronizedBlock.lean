import Vulnology.CWE.EmptySynchronizedBlock

namespace VulnologyTests.Proofs.EmptySynchronizedBlock

theorem case_585_to_1071 : (
open CWE in ∀ {C S : Type} {owner : C} {blocks : List (MonitorBlock C S)}, EmptySynchronizedBlock owner blocks → ∃ b ∈ blocks, b.callable = owner ∧ EmptyCodeBlock b.containsCode
) :=
@CWE.MonitorBlock.same_empty_site

theorem case_585_ordinary_empty : (
open CWE in EmptyCodeBlock (some []) ∧ ¬ EmptySynchronizedBlock "mark" ([] : List (MonitorBlock String Nat))
) :=
by decide

theorem case_585_empty_statements : (
open CWE in EmptySynchronizedBlock "mark" ([⟨⟨"mark",4,some [false,false]⟩,6⟩] : List (MonitorBlock String Nat))
) :=
by decide

theorem case_585_code_present : (
open CWE in ¬ EmptySynchronizedBlock "mark" ([⟨⟨"mark",4,some [false,true]⟩,6⟩] : List (MonitorBlock String Nat))
) :=
by decide

theorem case_585_foreign_callable : (
open CWE in ¬ EmptySynchronizedBlock "mark" ([⟨⟨"other",4,some []⟩,6⟩] : List (MonitorBlock String Nat))
) :=
by decide

theorem case_585_unknown_contents : (
open CWE in ¬ EmptySynchronizedBlock "mark" ([⟨⟨"mark",4,none⟩,6⟩] : List (MonitorBlock String Nat))
) :=
by decide

end VulnologyTests.Proofs.EmptySynchronizedBlock
