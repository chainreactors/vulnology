def may_read(grants, reader, document):
    return (reader,) in grants
