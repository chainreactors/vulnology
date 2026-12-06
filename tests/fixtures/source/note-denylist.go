package edition

import (
	"html/template"
	"net/http"
	"strings"
)

var notePage = template.Must(template.New("note").Parse(
	"<!doctype html><html><head><title>Note</title></head><body><p>{{.}}</p></body></html>"))

var refusedMarkers = []string{"<script", "javascript:"}

func serveNote(w http.ResponseWriter, r *http.Request) {
	note := r.URL.Query().Get("note")
	lowered := strings.ToLower(note)
	for _, marker := range refusedMarkers {
		if strings.Contains(lowered, marker) {
			http.Error(w, "note refused", http.StatusBadRequest)
			return
		}
	}
	w.Header().Set("Content-Type", "text/html; charset=utf-8")
	if err := notePage.Execute(w, note); err != nil {
		panic(err)
	}
}
