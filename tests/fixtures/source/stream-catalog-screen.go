package catalog

import "fmt"

type entry struct {
	Name, File, Part, Volume, Kind, Event string
}

type handling struct {
	Eligible bool
	Notice   string
}

// Screen normalized catalog records. Only an ordinary entry can proceed to
// selection. Completed stream usage is a separate audit event.
func screen(e entry) (handling, error) {
	if e.Name == "" || e.File == "" || e.Part == "" {
		return handling{}, fmt.Errorf("incomplete record identity")
	}
	if e.Event != "selection" && e.Event != "completed" {
		return handling{}, fmt.Errorf("unknown catalog event")
	}
	switch {
	case e.Volume == "NTFS" && e.Kind == "default",
		e.Volume == "HFS+" && e.Kind == "ordinary":
		return handling{Eligible: e.Event == "selection", Notice: "ordinary"}, nil
	case e.Volume == "NTFS" && e.Kind == "named":
		if e.Event == "completed" {
			return handling{Notice: "stream use recorded"}, nil
		}
		return handling{Notice: "stream selection refused"}, nil
	case e.Volume == "HFS+" && (e.Kind == "data fork" || e.Kind == "resource fork"):
		return handling{Notice: "fork requires separate review"}, nil
	default:
		return handling{}, fmt.Errorf("unrecognized volume and part")
	}
}
