import Vulnology.CWE.ClientTrustModel

namespace VulnologyTests.Proofs.ClientTrustModel

theorem case_603_absent_server_check : (
open CWE in ∀ {S F V A I E : Type} (m : ClientSideAuthentication S F V A I E) (s : S), UseOfClientSideAuthentication m s → ¬ WeakAuthentication m.authentication.authentication s
) :=
open CWE in fun m s weak => m.authentication.authentication.nonacceptance_excludes_weak (fun accepted => by
  have absent := weak.2.2.2.2.1
  rw [absent] at accepted
  contradiction)

theorem case_603_to_602_same_client_condition : (
open CWE in ∀ {S F V A I E : Type} (m : ClientSideAuthentication S F V A I E) (s : S),
  UseOfClientSideAuthentication m s → ClientSideEnforcementOfServerSideSecurity m.client s
) :=
open CWE in fun m s ⟨scope, protection, _, ⟨field, original, bypass, _⟩, _⟩ => ⟨scope, protection, field, original, bypass⟩

end VulnologyTests.Proofs.ClientTrustModel
