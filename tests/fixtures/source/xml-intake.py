def receive(feed, schema, check, allow, validate, inbox):
    record = feed.read()
    if check and not validate(record, schema):
        return False
    if allow:
        inbox.append(record)
    return allow
