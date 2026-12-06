package lengths

import (
	"bytes"
	"encoding/json"
	"os"
	"testing"
)

func TestRecordedLengths(t *testing.T) {
	raw, err := os.ReadFile("observations.json")
	if err != nil {
		t.Fatal(err)
	}
	var rows []struct {
		Text           *string
		NativeUnits    []byte
		ReturnedLength *int
	}
	if err := json.Unmarshal(raw, &rows); err != nil {
		t.Fatal(err)
	}
	for i, row := range rows {
		if row.Text == nil || row.NativeUnits == nil || row.ReturnedLength == nil {
			t.Fatalf("missing string-length evidence at row %d", i)
		}
		if !bytes.Equal(row.NativeUnits, []byte(*row.Text)) {
			t.Fatalf("native string differs from recorded bytes at row %d", i)
		}
		got := Probe("different parameter", string(row.NativeUnits))
		if got != *row.ReturnedLength {
			t.Fatalf("row %d returned %d, recorded %d", i, got, *row.ReturnedLength)
		}
	}
}
