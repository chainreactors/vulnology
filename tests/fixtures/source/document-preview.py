def can_preview(entitled, reader, document, review_enabled):
    if review_enabled:
        return entitled(reader, document)
    return False
