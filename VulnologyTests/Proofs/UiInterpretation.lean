import Vulnology.CWE.UiInterpretation

namespace VulnologyTests.Proofs.UiInterpretation

theorem case_450_distinct_meanings : (
open CWE CWE.UIInterpretation in ∀ {I A : Type} {m : Model I A} {i}, MultipleInterpretationsOfUIInput m i → ∃ chosen better, m.selectedByUI i = some chosen ∧ m.candidate i chosen ∧ m.candidate i better ∧ chosen ≠ better
) :=
CWE.UIInterpretation.distinct_candidate

theorem case_450_timely_prompt : (
open CWE CWE.UIInterpretation in ∀ {I A : Type} {m : Model I A} {i}, (∀ a, m.selectedByUI i = some a → m.prompted i a) → ¬ MultipleInterpretationsOfUIInput m i
) :=
CWE.UIInterpretation.prompted

theorem case_450_weaker_product_choice : (
open CWE CWE.UIInterpretation in let e : Assessment := ⟨["A","B"],[("A","B")],some (.product,"B"),[]⟩; MultipleInterpretationsOfUIInput e.model ()
) :=
by decide

theorem case_450_user_choice : (
open CWE CWE.UIInterpretation in let e : Assessment := ⟨["A","B"],[("A","B")],some (.user,"B"),[]⟩; ¬ MultipleInterpretationsOfUIInput e.model ()
) :=
by decide

theorem case_450_equivalent : (
open CWE CWE.UIInterpretation in let e : Assessment := ⟨["A","B"],[("A","B"),("B","A")],some (.product,"B"),[]⟩; ¬ MultipleInterpretationsOfUIInput e.model ()
) :=
by decide

theorem case_450_unrelated_prompt : (
open CWE CWE.UIInterpretation in let e : Assessment := ⟨["A","B"],[("A","B")],some (.product,"B"),["A"]⟩; MultipleInterpretationsOfUIInput e.model ()
) :=
by decide

end VulnologyTests.Proofs.UiInterpretation
