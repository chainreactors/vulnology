import Vulnology.CWE.CredentialProvenanceModel

namespace VulnologyTests.Proofs.CredentialProvenanceModel

theorem case_259_to_798_refinement : (
open CWE in ∀ {Site Deployment Credential : Type} {m : HardCodedCredential Site Deployment Credential} {site}
    (weakness : UseOfHardCodedPassword m site),
  UseOfHardCodedCredentials m site
) :=
@CWE.hardCodedPassword_implies_hardCodedCredentials

theorem case_1393_to_1392_refinement : (
open CWE in ∀ {Site Deployment Credential : Type} {m : DefaultCredential Site Deployment Credential} {site}
    (weakness : UseOfDefaultPassword m site),
  UseOfDefaultCredentials m site
) :=
@CWE.defaultPassword_implies_defaultCredentials

theorem case_1394_to_1392_refinement : (
open CWE in ∀ {Site Deployment Credential : Type} {m : DefaultCredential Site Deployment Credential} {site}
    (weakness : UseOfDefaultCryptographicKey m site),
  UseOfDefaultCredentials m site
) :=
@CWE.defaultKey_implies_defaultCredentials

theorem case_321_to_798_refinement : (
open CWE in ∀ {Site : Type} {Deployment : Type} {Credential : Type}
  {m : HardCodedCredential Site Deployment Credential} {site : Site},
  UseOfHardCodedCryptographicKey m site → UseOfHardCodedCredentials m site
) :=
@CWE.hardCodedKey_implies_hardCodedCredentials

end VulnologyTests.Proofs.CredentialProvenanceModel
