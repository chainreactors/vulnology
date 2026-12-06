package envelope

import "crypto/cipher"

func FileColour(box cipher.AEAD, label []byte, deliver bool, send func([]byte) error) ([]byte, error) {
	sealed := box.Seal(nil, nil, label, nil)
	if deliver {
		return sealed, send(sealed)
	}
	return sealed, nil
}
