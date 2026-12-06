package labels

import "regexp"

var labelPattern = regexp.MustCompile("^[a-z]+$")

func matchLabel(text string) bool {
	return labelPattern.MatchString(text)
}
