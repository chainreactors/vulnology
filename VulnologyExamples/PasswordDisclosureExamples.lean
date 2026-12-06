import VulnologyExamples.PasswordRepresentationExamples
import Vulnology.CWE.PasswordEncodingDisclosure

namespace CWE.PasswordDisclosureExamples
open DataProtectionProtocol PasswordRepresentationProtocol PasswordRepresentationExamples

theorem administrator_only :
    RecoverablePasswordStorage (directModel (.idealSealed 50) storedRequest true (some [(9, 50)]) 1) () ∧
    ¬ InsufficientlyProtectedCredentials (credentials (representedOutput (.idealSealed 50)) storedRequest) () :=
  ⟨authorized_sealed_administrator_can_recover, administrator_recovery_is_not_unauthorized_credential_exposure⟩

theorem encoded_without_reader :
    let r := {storedRequest with observable := []}
    WeakPasswordEncoding (encodingModel publicEncodingRequest) () ∧
      artifact (representedOutput .publicEncoding r) = some ((encode r.information .publicEncoding).1, r.location) ∧
      ¬ InsufficientlyProtectedCredentials (credentials (representedOutput .publicEncoding) r) () := by
  dsimp only
  refine ⟨actual_public_encoding_is_weak, rfl, ?_⟩
  rintro ⟨_, _, _, actor, _, _, ⟨observed, _⟩, _⟩
  exact List.not_mem_nil observed

end CWE.PasswordDisclosureExamples
