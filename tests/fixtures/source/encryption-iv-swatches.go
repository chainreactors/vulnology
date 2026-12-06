package envelope

import (
	"crypto/aes"
	"crypto/cipher"
	"crypto/rand"
	"sync"
)

func NewSwatchSealer() (func([16]byte) ([]byte, bool), error) {
	var key [32]byte
	if _, err := rand.Read(key[:]); err != nil {
		return nil, err
	}
	block, err := aes.NewCipher(key[:])
	if err != nil {
		return nil, err
	}
	box, err := cipher.NewGCM(block)
	if err != nil {
		return nil, err
	}
	var lock sync.Mutex
	var next uint16
	return func(label [16]byte) ([]byte, bool) {
		lock.Lock()
		defer lock.Unlock()
		if next == 4 {
			return nil, false
		}
		var nonce [12]byte
		nonce[11] = byte(next)
		next++
		sealed := box.Seal(nil, nonce[:], label[:], nil)
		return append(nonce[:], sealed...), true
	}, nil
}
