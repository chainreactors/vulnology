package envelope

import (
	"crypto/aes"
	"crypto/cipher"
	"crypto/rand"
)

func NewTileEncoder() (func([16]byte) ([]byte, bool), error) {
	var key [32]byte
	if _, err := rand.Read(key[:]); err != nil {
		return nil, err
	}
	block, err := aes.NewCipher(key[:])
	if err != nil {
		return nil, err
	}
	return func(label [16]byte) ([]byte, bool) {
		var iv [aes.BlockSize]byte
		if _, err := rand.Read(iv[:]); err != nil {
			return nil, false
		}
		var sealed [aes.BlockSize]byte
		cipher.NewCBCEncrypter(block, iv[:]).CryptBlocks(sealed[:], label[:])
		return append(iv[:], sealed[:]...), true
	}, nil
}
