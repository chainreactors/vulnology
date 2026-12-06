package example

import "os"

func Mirror(a, b *os.File, data []byte) {
	a.Write(data)
	b.Write(data)
}
