package edition

import (
	"html/template"
	"io"
	"net/url"
)

var catalogPage = template.Must(template.New("catalog").Parse(
	"<!doctype html><html><head><title>Catalog</title></head><body><img src=\"{{.Image}}\" alt=\"{{.Label}}\"><a href=\"{{.Details}}\">{{.Label}}</a></body></html>"))

func catalogLink(path, label string) string {
	query := url.Values{"label": {label}, "view": {"catalog"}}
	target := url.URL{Scheme: "https", Host: "catalog.invalid", Path: path, RawQuery: query.Encode()}
	return target.String()
}

func renderCatalog(w io.Writer, label string) error {
	return catalogPage.Execute(w, struct{ Image, Details, Label string }{
		catalogLink("/covers", label), catalogLink("/details", label), label,
	})
}
