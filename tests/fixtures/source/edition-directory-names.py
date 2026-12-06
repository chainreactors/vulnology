def edition_filter(name):
    if name is None or name == "":
        return None
    literal = "".join(f"\\{octet:02x}" for octet in name.encode("utf-8"))
    return "(cn=" + literal + ")"
