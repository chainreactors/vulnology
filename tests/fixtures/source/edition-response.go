package edition

import (
	"html/template"
	"net/http"
	"strconv"
)

var editionPage = template.Must(template.New("edition").Parse(
	"<!doctype html><html><head><title>{{.Title}}</title></head><body><p>{{.Label}}</p></body></html>"))

func serveEdition(w http.ResponseWriter, r *http.Request) {
	params := r.URL.Query()
	title, status := "Edition", http.StatusOK
	if _, err := strconv.ParseUint(params.Get("revision"), 10, 16); err != nil {
		title, status = "Edition unavailable", http.StatusUnprocessableEntity
	}
	w.Header().Set("Content-Type", "text/html; charset=utf-8")
	w.WriteHeader(status)
	if err := editionPage.Execute(w, struct{ Title, Label string }{title, params.Get("label")}); err != nil {
		panic(err)
	}
}
