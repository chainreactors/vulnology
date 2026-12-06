package archive

type Encoder interface{ Encode() string }
type OrderedKey interface {
	Equal(string) bool
	Less(string) bool
}

type Record string

func (r Record) Equal(other string) bool { return string(r) == other }
func (r *Record) Encode() string         { return string(*r) }

// This method has the right name but the wrong parameter for OrderedKey.
func (r Record) Less(other int) bool { return len(r) < other }

type Stored struct{ Record }

func (s Stored) Less(other string) bool { return string(s.Record) < other }

func ValueEncoding(value Record) bool {
	_, ok := any(value).(Encoder)
	return ok
}
func PointerEncoding(value *Record) bool {
	_, ok := any(value).(Encoder)
	return ok
}
func ValueOrdering(value Record) bool {
	_, ok := any(value).(OrderedKey)
	return ok
}
func StoredOrdering(value Stored) bool {
	_, ok := any(value).(OrderedKey)
	return ok
}
