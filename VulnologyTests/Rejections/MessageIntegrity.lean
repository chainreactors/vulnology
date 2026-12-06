import VulnologyTests.Assert
import Vulnology.CWE.MessageIntegrity

namespace VulnologyTests.Rejections.MessageIntegrity

-- whole-message-coverage-overclaim
expect_proof_error
example : (
open CWE in MissingIntegrityCheckSupport (TransmissionIntegrity.forMessage (fun _ : Bool => True) (fun _ : Bool => True) (fun _ _ => True)) ()
) :=
open CWE in by
  apply (TransmissionIntegrity.missing_message_check_iff ..).mpr
  intro check _
  exact ⟨!check, trivial, by decide⟩

end VulnologyTests.Rejections.MessageIntegrity
