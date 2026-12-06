def preview(root, label, select, perform):
    name = label.lower() if select else "alpha"
    filename = name + ".txt"
    if perform:
        with open(root / filename, encoding="utf-8") as stream:
            return stream.read()
    return filename
