def store_note(execute, value):
    return execute("INSERT INTO notes(value) VALUES (?)", (value,))
