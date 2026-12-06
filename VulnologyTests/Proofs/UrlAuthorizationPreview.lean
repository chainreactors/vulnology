import Vulnology.CWE.UrlAuthorizationPreview

namespace VulnologyTests.Proofs.UrlAuthorizationPreview

theorem case_551_agreed_outcome : (
open CWE CWE.URLAuthorizationOrder in Examples.publicLabel.holds ∧ ∀ c d, ¬ IncorrectAuthorization (Examples.publicLabel.model c d).authorization ()
) :=
CWE.URLAuthorizationOrder.Examples.agreed

theorem case_551_omitted_resolution : (
open CWE CWE.URLAuthorizationOrder in Examples.omitted.holds ∧ ∀ c d, ¬ IncorrectBehaviorOrder (Examples.omitted.model c d).sequence.behaviors
) :=
CWE.URLAuthorizationOrder.Examples.no_second_event

theorem case_551_denied_public_label : (
open CWE CWE.URLAuthorizationOrder in Examples.refused.withWrong
) :=
CWE.URLAuthorizationOrder.Preview.mismatch_iff _ |>.mp rfl

theorem case_551_known_prior_resolution : (
open CWE CWE.URLAuthorizationOrder in ¬ ({Examples.publicLabel with parsedAt := some 0, checkedAt := 1} : Preview).holds
) :=
by intro h; have impossible := (CWE.URLAuthorizationOrder.Preview.holds_iff _).mpr h; exact Bool.noConfusion impossible

theorem case_551_absent_authorization : (
open CWE CWE.URLAuthorizationOrder in ¬ ({Examples.publicLabel with decision := none} : Preview).holds
) :=
by intro h; have impossible := (CWE.URLAuthorizationOrder.Preview.holds_iff _).mpr h; exact Bool.noConfusion impossible

end VulnologyTests.Proofs.UrlAuthorizationPreview
