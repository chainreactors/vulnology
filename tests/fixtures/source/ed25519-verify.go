package verifier

import signature "crypto/ed25519"

func Probe(message []byte, active, retired signature.PublicKey, proof []byte) bool {
	return signature.Verify(retired, message, proof)
}
