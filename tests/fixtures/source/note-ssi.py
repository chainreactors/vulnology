def render_note(note):
    escaped = note.replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;").replace('"', "&quot;")
    return '<!doctype html><title>Note</title><p>' + escaped + '</p><footer><!--#echo var="DOCUMENT_NAME" --></footer>\n'
