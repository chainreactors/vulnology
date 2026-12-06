def save_caption(label, permitted, quote, destination):
    if label not in permitted:
        return None
    return destination.write_text("LABEL = " + quote(label) + "\n", encoding="ascii")
