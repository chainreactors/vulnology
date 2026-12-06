package sample

// é shifts source byte offsets.
func Score(a bool) int {
	if a { return 1 }
	return 0
}

func Parallel(a bool) {
	if a {} else {}
}

func Unsupported(a, b bool) {
	if a && b {}
}
