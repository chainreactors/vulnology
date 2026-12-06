import Vulnology.CWE.AuthenticationModel

namespace VulnologyTests.Proofs.AuthenticationModel

theorem case_1390_to_287_refinement : (
open CWE in ∀ {Site Identity Evidence : Type} {m : Authentication Site Identity Evidence} {site} (h : WeakAuthentication m site),
  ImproperAuthentication m site
) :=
@CWE.weakAuthentication_implies_improperAuthentication

theorem case_306_to_287_refinement : (
open CWE in ∀ {Site Identity Evidence Function : Type} {m : CriticalAuthentication Site Identity Evidence Function} {site}
    (h : MissingCriticalAuthentication m site) (required : m.authentication.required site)
    (claim : ∃ identity, m.authentication.claimed site = some identity),
  ImproperAuthentication m.authentication site
) :=
@CWE.missingCriticalAuthentication_with_claim_implies_improperAuthentication

theorem case_1390_absent_or_negative_decision : (
open CWE in ∀ {S I E : Type} (a : Authentication S I E) (s : S),
    a.check s = none ∨ a.check s = some false → ¬ WeakAuthentication a s
) :=
open CWE in fun a s result => a.nonacceptance_excludes_weak (fun accepted => by
  rcases result with absent | denied <;> simp_all)

end VulnologyTests.Proofs.AuthenticationModel
