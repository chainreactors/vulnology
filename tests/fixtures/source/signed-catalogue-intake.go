package verifier

func Collect(rows []string, label string, verified, ready bool) []string {
	if verified && ready {
		return append(rows, label)
	}
	return rows
}
