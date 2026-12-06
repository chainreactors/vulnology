def lowercase(text):
    return text.lower()


def uppercase(text):
    return text.upper()


handlers = {"title": lowercase, "label": uppercase}


def dispatch(kind, enabled, text):
    if not enabled:
        return None
    handler = handlers.get(kind)
    if handler is None:
        return None
    return handler(text)
