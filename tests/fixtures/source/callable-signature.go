package example

func Format[T any](prefix, suffix string, value T, rest ...T) string {
	return prefix + suffix
}
