def shade(label):
    return label.lower()


def preview(route, enabled):
    if enabled and route == "/preview":
        return shade("SAMPLE_BLUE")
    return None
