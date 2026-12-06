def distribute(connect, document, preview, revise):
    reader = connect(document + "?mode=ro", uri=True)
    try:
        editor = connect(document + "?mode=rw", uri=True)
        try:
            return preview(reader), revise(editor)
        finally:
            editor.close()
    finally:
        reader.close()
