package exchange

import "crypto/tls"

func SendLabel(peer *tls.Conn, connect, deliver bool, label []byte) (int, error) {
	if !connect {
		return 0, nil
	}
	if err := peer.Handshake(); err != nil {
		return 0, err
	}
	if !deliver {
		return 0, nil
	}
	return peer.Write(label)
}
