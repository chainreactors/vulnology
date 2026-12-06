package verifier

import signer "crypto/ed25519"

func CheckSample(primary signer.PublicKey, packet []byte, secondary signer.PublicKey, attestation []byte) bool {
	return signer.Verify(primary, packet, attestation)
}
