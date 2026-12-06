package verifier

import (
	"crypto/ed25519"
	"encoding/hex"
	"encoding/json"
	"os"
	"testing"
)

// RFC 8032 §7.1, test vectors 1 and 2. Verify the empty message under
// the first key and then change only its position in the actual invocation.
func TestRecordedKeyUse(t *testing.T) {
	decode := func(value string) []byte {
		t.Helper()
		b, err := hex.DecodeString(value)
		if err != nil {
			t.Fatal(err)
		}
		return b
	}
	retired := ed25519.PublicKey(decode("d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a"))
	active := ed25519.PublicKey(decode("3d4017c3e843895a92b70aa74d1b7ebc9c982ccf2ec4968cc0cd55f12af4660c"))
	signature := decode("e5564300c360ac729086e2cc806e828a84877f1eb8e5d974d873e06522490155" +
		"5fb8821590a33bacc61e39701cf9b46bd25bf5f0595bbe24655141438e7a100b")
	if !Probe(nil, active, retired, signature) || Probe(nil, retired, active, signature) {
		t.Fatal("verification must depend on the public key in the retired parameter")
	}
	b, err := os.ReadFile("observation.json")
	if err != nil {
		t.Fatal(err)
	}
	var observation struct {
		PublicKeyHex string
		Consumed     bool
	}
	if err := json.Unmarshal(b, &observation); err != nil {
		t.Fatal(err)
	}
	if !observation.Consumed || observation.PublicKeyHex != hex.EncodeToString(retired) {
		t.Fatal("recorded key consumption disagrees with the native execution")
	}
}
