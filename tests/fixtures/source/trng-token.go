package edition

import (
	"encoding/hex"
	"errors"
	"io"
)

var errEntropyUnavailable = errors.New("entropy unavailable")

func drawToken(source io.Reader) (string, error) {
	buffer := make([]byte, 16)
	if _, err := io.ReadFull(source, buffer); err != nil {
		return "", errEntropyUnavailable
	}
	return hex.EncodeToString(buffer), nil
}
