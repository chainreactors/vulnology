package ledger

import (
	"context"
	"database/sql"
	"database/sql/driver"
	"encoding/json"
	"errors"
	"io"
	"os"
	"path/filepath"
	"reflect"
	"runtime"
	"testing"
)

type queryDispatch struct {
	Query   string
	Callers []string
	Line    int
	Writer  string
}

type pipeDriver struct {
	output     *os.File
	dispatches []queryDispatch
}

type pipeConn struct{ *pipeDriver }

func (d *pipeDriver) Open(string) (driver.Conn, error) { return pipeConn{d}, nil }
func (d *pipeDriver) Driver() driver.Driver            { return d }
func (d *pipeDriver) Connect(context.Context) (driver.Conn, error) {
	return d.Open("")
}
func (pipeConn) Close() error                        { return nil }
func (pipeConn) Prepare(string) (driver.Stmt, error) { return nil, errors.New("unexpected prepare") }
func (pipeConn) Begin() (driver.Tx, error)           { return nil, errors.New("unexpected transaction") }

func (c pipeConn) QueryContext(_ context.Context, query string, _ []driver.NamedValue) (driver.Rows, error) {
	d := queryDispatch{Query: query}
	var pcs [64]uintptr
	frames := runtime.CallersFrames(pcs[:runtime.Callers(1, pcs[:])])
	for {
		frame, more := frames.Next()
		d.Callers = append(d.Callers, frame.Function)
		if filepath.Base(frame.File) == "loop-platform.go" {
			d.Line = frame.Line
			break
		}
		if !more {
			break
		}
	}
	write := (*os.File).WriteString
	if _, err := write(c.output, query+"\n"); err != nil {
		return nil, err
	}
	d.Writer = runtime.FuncForPC(reflect.ValueOf(write).Pointer()).Name()
	c.dispatches = append(c.dispatches, d)
	// Delivery is complete. This local driver has no result set to hold open.
	return nil, sql.ErrNoRows
}

func TestLoopPlatformReplay(t *testing.T) {
	type trial struct {
		Entry      string
		Pages      int
		Bytes      string
		Dispatches []queryDispatch
	}
	var observations []trial
	for _, pages := range []int{0, 3} {
		for _, entry := range []string{"Body", "Headers", "Condition"} {
			reader, writer, err := os.Pipe()
			if err != nil {
				t.Fatal(err)
			}
			d := &pipeDriver{output: writer, dispatches: []queryDispatch{}}
			switch entry {
			case "Body":
				Body(writer, pages)
			case "Headers":
				Headers(writer, pages)
			case "Condition":
				db := sql.OpenDB(d)
				Condition(db, pages)
				if err := db.Close(); err != nil {
					t.Fatal(err)
				}
			}
			if err := writer.Close(); err != nil {
				t.Fatal(err)
			}
			data, err := io.ReadAll(reader)
			if err != nil {
				t.Fatal(err)
			}
			if err := reader.Close(); err != nil {
				t.Fatal(err)
			}
			observations = append(observations, trial{entry, pages, string(data), d.dispatches})
		}
	}
	out, err := os.OpenFile("report.json", os.O_CREATE|os.O_EXCL|os.O_WRONLY, 0600)
	if err != nil {
		t.Fatal(err)
	}
	if err := json.NewEncoder(out).Encode(observations); err != nil {
		t.Fatal(err)
	}
	if err := out.Close(); err != nil {
		t.Fatal(err)
	}
}
