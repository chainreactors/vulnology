def may_read(grants, reader, document):
    return (reader, document) in grants
