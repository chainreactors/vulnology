package edition

import (
	"os/exec"
	"strings"
)

func systemName() (string, string, error) {
	cmd := exec.Command("/usr/bin/uname", "-s")
	cmd.Env = []string{"PATH=/usr/bin:/bin", "LC_ALL=C"}
	out, err := cmd.Output()
	return cmd.Path, strings.TrimSpace(string(out)), err
}
