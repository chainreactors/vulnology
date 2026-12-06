import Vulnology.CWE.AuthenticationModel
import Vulnology.CWE.AuthenticationNames

/-! CWE-289, Base. Name-based authentication fails to sufficiently check an
available alias for the same actor/resource. Absence or unsafe acceptance is a
mechanism defect; actual entry capability is separate. No fabricated identity
claim is required for an anonymous resource-name bypass. -/
namespace CWE

abbrev ImproperAlternateNameAuthentication {Context : Type u}
    (m : AuthenticationNames Context Name Target Identity Evidence) (context : Context) : Prop :=
  m.nameBased context ∧ ∃ original alternate target,
    original ≠ alternate ∧ m.resolves context original target ∧ m.resolves context alternate target ∧
      m.available context alternate ∧ m.authentication.SiteApplies (context, alternate) ∧
        ¬ m.authentication.CheckSufficient (context, alternate)

theorem sufficientNameAuthentication_excludes_alternateNameFailure {Context : Type u}
    {m : AuthenticationNames Context Name Target Identity Evidence} {context}
    (sufficient : ∀ name, m.authentication.SiteApplies (context, name) →
      m.authentication.CheckSufficient (context, name)) : ¬ ImproperAlternateNameAuthentication m context := by
  rintro ⟨_, _, alternate, _, _, _, _, _, required, wrong⟩
  exact wrong (sufficient alternate required)

theorem alternateNameAuthentication_with_claim_implies_improperAuthentication {Context : Type u}
    {m : AuthenticationNames Context Name Target Identity Evidence} {context}
    (h : ImproperAlternateNameAuthentication m context)
    (claim : ∀ name, m.authentication.SiteApplies (context, name) →
      ∃ identity, m.authentication.claimed (context, name) = some identity) :
    ∃ name, ImproperAuthentication m.authentication (context, name) := by
  rcases h with ⟨_, _, alternate, _, _, _, _, _, required, wrong⟩
  exact ⟨alternate, ⟨⟨required, claim alternate required⟩, wrong⟩⟩

end CWE
