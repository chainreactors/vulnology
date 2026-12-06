package edition

import (
	"crypto"
	"crypto/rand"
	"crypto/rsa"
	"crypto/sha256"
	"crypto/sha512"
	"errors"
)

func ApplyEditionRSA(action string, key *rsa.PublicKey, message, signature []byte) ([]byte, error) {
	switch action {
	case "seal":
		return rsa.EncryptOAEP(sha256.New(), rand.Reader, key, message, []byte("edition"))
	case "verify":
		digest := sha512.Sum384(message)
		return nil, rsa.VerifyPSS(key, crypto.SHA384, digest[:], signature, &rsa.PSSOptions{SaltLength: rsa.PSSSaltLengthEqualsHash})
	case "preview":
		return nil, nil
	default:
		return nil, errors.New("unsupported edition action")
	}
}
