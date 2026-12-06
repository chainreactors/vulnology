def read_edition(label, capacity, as_text, reader):
    raw = label.encode("utf-8")
    if raw[capacity:]:
        return None
    if as_text:
        if b"\x00" in raw:
            return None
        return reader(label)
    return reader(raw)
