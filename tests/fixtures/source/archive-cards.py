def archive_cards(heading, annotation, together, index_note, deposit):
    if together:
        deposit((heading, annotation), (heading, annotation) if index_note else (heading,))
    else:
        deposit((heading,), (heading,))
        deposit((annotation,), (annotation,) if index_note else ())
