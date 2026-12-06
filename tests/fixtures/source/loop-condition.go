package sample

// é precedes the evidence.
func Match(n int) { for n > 0 { n-- } }
func Shadow(n int) { for n > 0 { n := 0; n = n + 1; break } }
func Unreachable(n int) { for n > 0 { break; n-- } }
func Unsupported(n *int) { for *n > 0 { *n = 0 } }
