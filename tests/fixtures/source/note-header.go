package edition

import (
	"net/http"
	"net/url"
)

func serveNoteHeader(w http.ResponseWriter, r *http.Request) {
	note := r.URL.Query().Get("note")
	w.Header().Set("X-Note", url.PathEscape(note))
	w.WriteHeader(http.StatusNoContent)
}
