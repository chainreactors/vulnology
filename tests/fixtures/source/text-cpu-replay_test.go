package text

import (
	"crypto/sha256"
	"encoding/json"
	"fmt"
	"os"
	"runtime"
	"syscall"
	"testing"
)

type workload struct {
	Left     string `json:"left"`
	Right    string `json:"right"`
	Expected string `json:"expected"`
	Calls    int    `json:"calls"`
	Rounds   int    `json:"rounds"`
}

type sample struct {
	Function       string `json:"function"`
	Calls          int    `json:"calls"`
	Mismatches     int    `json:"mismatches"`
	CPUNanoseconds int64  `json:"cpuNs"`
}

type receipt struct {
	Format    string   `json:"format"`
	Source    string   `json:"sourceRevision"`
	Driver    string   `json:"driverRevision"`
	Workload  string   `json:"workloadRevision"`
	GoVersion string   `json:"goVersion"`
	OS        string   `json:"os"`
	Arch      string   `json:"arch"`
	Samples   []sample `json:"samples"`
}

func read(t *testing.T, file string) []byte {
	t.Helper()
	raw, err := os.ReadFile(file)
	if err != nil {
		t.Fatal(err)
	}
	return raw
}

func digest(raw []byte) string { return fmt.Sprintf("%x", sha256.Sum256(raw)) }

func cpuTime(t *testing.T) int64 {
	t.Helper()
	var usage syscall.Rusage
	if err := syscall.Getrusage(syscall.RUSAGE_SELF, &usage); err != nil {
		t.Fatal(err)
	}
	return usage.Utime.Nano() + usage.Stime.Nano()
}

func measure(t *testing.T, w workload, name string, call func(string, string) string) sample {
	var misses int
	start := cpuTime(t)
	for i := 0; i < w.Calls; i++ {
		if call(w.Left, w.Right) != w.Expected {
			misses++
		}
	}
	cost := cpuTime(t) - start
	if cost <= 0 {
		t.Fatalf("unresolved process CPU interval for %s: %d ns", name, cost)
	}
	return sample{name, w.Calls, misses, cost}
}

func TestCompareTextCPU(t *testing.T) {
	previous := runtime.GOMAXPROCS(1)
	defer runtime.GOMAXPROCS(previous)
	raw := read(t, "text-cpu-workload.json")
	var w workload
	if err := json.Unmarshal(raw, &w); err != nil {
		t.Fatal(err)
	}
	if w.Calls < 1 || w.Calls > 10000000 || w.Rounds < 1 || w.Rounds > 10 {
		t.Fatal("workload count outside supported bounds")
	}
	r := receipt{
		Format: "witness-go-process-cpu/1", Source: digest(read(t, "text-construction.go")),
		Driver: digest(read(t, "text-cpu-replay_test.go")), Workload: digest(raw),
		GoVersion: runtime.Version(), OS: runtime.GOOS, Arch: runtime.GOARCH,
	}
	for i := 0; i < w.Rounds; i++ {
		if i%2 == 0 {
			r.Samples = append(r.Samples, measure(t, w, "Join", Join), measure(t, w, "Keep", Keep))
		} else {
			r.Samples = append(r.Samples, measure(t, w, "Keep", Keep), measure(t, w, "Join", Join))
		}
	}
	result, err := json.MarshalIndent(r, "", "  ")
	if err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile("text-cpu-receipt.json", append(result, '\n'), 0600); err != nil {
		t.Fatal(err)
	}
}
