package catalog

import (
	"bytes"
	"crypto/ed25519"
	"fmt"
)

type reading struct {
	Feed, Batch, Claim string
	Value              []byte
}

type decision struct {
	SignatureValid bool
	PrimaryUsed    bool
	Comparison     string
	Applied        bool
	Disposition    string
}

func publish(mode string, primary reading, key ed25519.PublicKey, signature []byte, peer *reading) (decision, error) {
	if mode != "single" && mode != "observe" && mode != "require" {
		return decision{}, fmt.Errorf("unknown correlation policy")
	}
	if len(key) != ed25519.PublicKeySize || primary.Feed == "" || primary.Batch == "" || primary.Claim == "" {
		return decision{}, fmt.Errorf("incomplete primary receipt")
	}
	result := decision{SignatureValid: ed25519.Verify(key, primary.Value, signature), Comparison: "none"}
	if !result.SignatureValid {
		result.Disposition = "signature rejected"
		return result, nil
	}
	result.PrimaryUsed = true
	if mode != "single" {
		switch {
		case peer == nil:
			result.Comparison = "unavailable"
		case peer.Feed == "" || peer.Batch != primary.Batch || peer.Claim != primary.Claim:
			result.Comparison = "different scope"
		case bytes.Equal(primary.Value, peer.Value):
			result.Comparison = "agrees"
		default:
			result.Comparison = "differs"
		}
	}
	if mode == "require" {
		result.Applied = true
		if result.Comparison != "agrees" {
			result.Disposition = "held"
			return result, nil
		}
	}
	result.Disposition = "published"
	return result, nil
}
