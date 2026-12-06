package archive

import "testing"

func TestArchiveProtocols(t *testing.T) {
	record := Record("key")
	stored := Stored{record}
	if ValueEncoding(record) || !PointerEncoding(&record) || ValueOrdering(record) || !StoredOrdering(stored) {
		t.Fatal("unexpected interface membership")
	}
	var encoder Encoder = &record
	var key OrderedKey = stored
	if encoder.Encode() != "key" || !key.Equal("key") || key.Equal("other") || !key.Less("later") {
		t.Fatal("unexpected result from resolved methods")
	}
}
