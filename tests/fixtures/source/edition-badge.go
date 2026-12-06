package edition

import (
	"errors"
	"html/template"
	"io"
	"unicode/utf8"
)

var badges = template.Must(template.New("edition").Parse(
	`{{define "mark"}}<!doctype html><title>Edition</title><p><mark>Card</mark></p>{{end}}{{define "em"}}<!doctype html><title>Edition</title><p><em>Card</em></p>{{end}}`))

var (
	invalidEncoding   = errors.New("invalid identifier encoding")
	invalidIdentifier = errors.New("invalid identifier character")
	unknownIdentifier = errors.New("unknown identifier")
)

func renderBadge(w io.Writer, key []byte) error {
	if !utf8.Valid(key) {
		return invalidEncoding
	}
	for _, unit := range key {
		if unit < 'a' || unit > 'z' {
			return invalidIdentifier
		}
	}
	var name string
	switch string(key) {
	case "mark", "highlight":
		name = "mark"
	case "em":
		name = "em"
	default:
		return unknownIdentifier
	}
	return badges.ExecuteTemplate(w, name, nil)
}
