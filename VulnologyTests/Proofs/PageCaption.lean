import Vulnology.CWE.PageCaption

namespace VulnologyTests.Proofs.PageCaption

theorem case_79_cross_user : (
open CWE CWE.WebPageGeneration in (⟨"page","page","editor","visitor",.activeContent⟩ : Caption).violation
) :=
by decide

theorem case_79_author_only : (
open CWE CWE.WebPageGeneration in ∀ c : Caption, c.author = c.reader → ¬ c.violation
) :=
CWE.WebPageGeneration.Caption.only_author

theorem case_79_different_page : (
open CWE CWE.WebPageGeneration in ∀ c : Caption, c.generated ≠ c.delivered → ¬ c.violation
) :=
CWE.WebPageGeneration.Caption.other_page

theorem case_79_formatting_only : (
open CWE CWE.WebPageGeneration in ∀ c : Caption, c.role = .formatting → DownstreamInjection c.model.elements () ∧ ¬ c.violation
) :=
CWE.WebPageGeneration.Caption.formatting_only

end VulnologyTests.Proofs.PageCaption
