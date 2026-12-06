package example

import (
	dbsql "database/sql"
	"os"
)

type Client struct{}
type Archive struct{}

func (Client) Collect(db *dbsql.DB, archive *os.File, data []byte) {
	db.Exec("SELECT 1")
	for range 3 {
		db.Exec("SELECT 2")
	}
	db.QueryRow("SELECT 3")
	archive.Write(data)
	archive.Write(data)
}

func (Archive) Collect(f *os.File) {
	f.WriteString("ok")
}

func Empty() {
	_ = func(f *os.File) { f.WriteString("nested") }
}
