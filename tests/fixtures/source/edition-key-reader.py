def read_edition(connection, account, number):
    cursor = connection.execute("SELECT id, owner, label FROM edition WHERE id = ? AND owner = ?", (number, account))
    return cursor.fetchall()
