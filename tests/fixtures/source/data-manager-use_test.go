package example

import (
	"bytes"
	"context"
	"database/sql"
	"database/sql/driver"
	"encoding/json"
	"errors"
	"io"
	"os"
	"path/filepath"
	"runtime"
	"slices"
	"strings"
	"testing"
)

type useReceipt struct{ Site, Binding, Component int }
type sourceSite struct {
	Site     int
	Method   string
	Receiver struct{ Binding int }
}

// The driver records the source frame of the actual database/sql dispatch.
type observedManager struct {
	t             *testing.T
	component     int
	byLine        map[int]sourceSite
	receipts      []useReceipt
	expectedEntry []int
	db            *sql.DB
	archive       *os.File
}

// The same component mediates entry in the wrapped calling context.
func (m *observedManager) collect(data []byte) { Client{}.Collect(m.db, m.archive, data) }

func (m *observedManager) record(method string) {
	m.t.Helper()
	var pcs [64]uintptr
	frames := runtime.CallersFrames(pcs[:runtime.Callers(2, pcs[:])])
	var found bool
	var entry []int
	for {
		frame, more := frames.Next()
		if strings.HasSuffix(frame.Function, ".Client.Collect") && filepath.Base(frame.File) == "probe.go" {
			site, ok := m.byLine[frame.Line]
			if !ok || site.Method != method {
				m.t.Fatalf("unresolved %s dispatch at %s:%d", method, frame.File, frame.Line)
			}
			m.receipts = append(m.receipts, useReceipt{site.Site, site.Receiver.Binding, m.component})
			found = true
		}
		if found && strings.HasSuffix(frame.Function, ".(*observedManager).collect") {
			entry = append(entry, m.component)
		}
		if !more {
			break
		}
	}
	if !found || !slices.Equal(entry, m.expectedEntry) {
		m.t.Fatalf("unresolved manager path for %s: found=%v entry=%v expected=%v", method, found, entry, m.expectedEntry)
	}
}

func (m *observedManager) Open(string) (driver.Conn, error) { return m, nil }
func (*observedManager) Close() error                       { return nil }
func (*observedManager) Prepare(string) (driver.Stmt, error) {
	return nil, errors.New("unexpected prepare")
}
func (*observedManager) Begin() (driver.Tx, error) { return nil, errors.New("unexpected transaction") }
func (m *observedManager) ExecContext(context.Context, string, []driver.NamedValue) (driver.Result, error) {
	m.record("Exec")
	return driver.RowsAffected(1), nil
}
func (m *observedManager) QueryContext(context.Context, string, []driver.NamedValue) (driver.Rows, error) {
	m.record("QueryRow")
	return emptyRows{}, nil
}

type emptyRows struct{}

func (emptyRows) Columns() []string         { return []string{"value"} }
func (emptyRows) Close() error              { return nil }
func (emptyRows) Next([]driver.Value) error { return io.EOF }

func TestManagerDispatch(t *testing.T) {
	t.Run("direct", func(t *testing.T) { replay(t, "direct.json", false) })
	t.Run("mediated", func(t *testing.T) { replay(t, "mediated.json", true) })
}

func replay(t *testing.T, environment string, mediated bool) {
	read := func(path string) []byte {
		t.Helper()
		raw, err := os.ReadFile(path)
		if err != nil {
			t.Fatal(err)
		}
		return raw
	}
	var report struct{ Accesses []sourceSite }
	if err := json.Unmarshal(read("report.json"), &report); err != nil {
		t.Fatal(err)
	}
	var env struct {
		Uses          []useReceipt
		EntryManagers *[]int
	}
	if err := json.Unmarshal(read(environment), &env); err != nil {
		t.Fatal(err)
	}
	if env.EntryManagers == nil {
		t.Fatal("missing environment entry path")
	}
	source := read("probe.go")
	manager := &observedManager{t: t, component: 10, expectedEntry: *env.EntryManagers, byLine: map[int]sourceSite{}}
	for _, site := range report.Accesses {
		if site.Site < 0 || site.Site >= len(source) {
			t.Fatalf("invalid site %d", site.Site)
		}
		line := 1 + bytes.Count(source[:site.Site], []byte{'\n'})
		if _, occupied := manager.byLine[line]; occupied {
			t.Fatalf("ambiguous call at line %d", line)
		}
		manager.byLine[line] = site
	}
	sql.Register(t.Name(), manager)
	db, err := sql.Open(t.Name(), "")
	if err != nil {
		t.Fatal(err)
	}
	defer db.Close()
	file, err := os.CreateTemp(t.TempDir(), "archive")
	if err != nil {
		t.Fatal(err)
	}
	defer file.Close()
	if mediated {
		manager.db, manager.archive = db, file
		manager.collect([]byte("ok"))
	} else {
		Client{}.Collect(db, file, []byte("ok"))
	}
	if got := string(read(file.Name())); got != "okok" {
		t.Fatalf("unexpected direct file output %q", got)
	}
	if len(manager.receipts) == 0 || !slices.Equal(manager.receipts, env.Uses) {
		t.Fatalf("observed %+v, recorded %+v", manager.receipts, env.Uses)
	}
	t.Logf("manager dispatches %+v", manager.receipts)
}
