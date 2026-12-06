import Vulnology.CWE.PageContribution

namespace VulnologyTests.Proofs.PageContribution

theorem case_79_request : (
open CWE CWE.WebPageGeneration in ∀ {I W U K : Type} (s : Sources I W U K) a i w, s.controls a i → s.request i w → Contribution s a i w
) :=
by intro I W U K s a i w controls used; exact .request controls used

theorem case_79_client : (
open CWE CWE.WebPageGeneration in ∀ {I W U K : Type} (s : Sources I W U K) a i w, s.controls a i → s.clientInput i w → Contribution s a i w
) :=
by intro I W U K s a i w controls used; exact .client controls used

theorem case_79_stored_then_client : (
open CWE CWE.WebPageGeneration in ∀ {I W M U K : Type} (g : WebPageGeneration I W M U) (s : Sources I W U K) a k i before after, s.wrote a k i → s.read k i before → s.clientUpdate i before after → (withSources g s).contributes a i after
) :=
by intro I W M U K g s a k i before after wr rd up; exact CWE.WebPageGeneration.stored_update g s wr rd up

theorem case_79_different_record : (
open CWE CWE.WebPageGeneration in ∃ s : Sources Unit Unit Unit Bool, s.wrote () false () ∧ s.read true () () ∧ ¬ Contribution s () () ()
) :=
CWE.WebPageGeneration.different_record

end VulnologyTests.Proofs.PageContribution
