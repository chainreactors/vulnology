import Vulnology.CWE.HttpQuery

namespace VulnologyTests.Proofs.HttpQuery

theorem case_598_receipt : (
open CWE CWE.HttpQuery in ∀ {M I : Type} [DecidableEq I] (r : Receipt M I), r.hasSensitiveQuery = true ↔ UseOfHttpRequestWithSensitiveQueryString r.model
) :=
@CWE.HttpQuery.Receipt.correct

theorem case_598_all_methods : (
open CWE CWE.HttpQuery in ∀ {M N I : Type} (m : M) (n : N) (units sensitive : List I), UseOfHttpRequestWithSensitiveQueryString (Receipt.mk (some m) units sensitive).model ↔ UseOfHttpRequestWithSensitiveQueryString (Receipt.mk (some n) units sensitive).model
) :=
@CWE.HttpQuery.method_independent

theorem case_598_unprocessed : (
open CWE CWE.HttpQuery in ∀ {M I : Type} (units sensitive : List I), ¬ UseOfHttpRequestWithSensitiveQueryString (Receipt.mk (none : Option M) units sensitive).model
) :=
@CWE.HttpQuery.processing_required

end VulnologyTests.Proofs.HttpQuery
