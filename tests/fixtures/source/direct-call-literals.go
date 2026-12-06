package example

func Sink(from, to int, enabled bool) {}

// 保留原始 UTF-8 字节位置。
func Forward(source, destination int, enabled bool) {
	Sink(3, 7, true)
}

func Literal() {
	Sink(0, 7, true)
}

func Repeated(source int) {
	Sink(source, source, false)
}

func Recursive(value int) {
	Recursive(value)
}

func Shadowed(true bool) {
	Sink(0, 7, true)
}
