package ledger

import (
	"database/sql"
	"os"
)

func Body(file *os.File, pages int) {
	file.WriteString("begin")
	for range pages {
		file.WriteString("page")
	}
	file.WriteString("end")
}

func Condition(db *sql.DB, pages int) {
	for pages > 0 && db.QueryRow("SELECT 1") != nil {
		pages--
	}
}

func Headers(file *os.File, pages int) {
	for file.WriteString("begin"); pages > 0; file.WriteString("next") {
		pages--
	}
}
