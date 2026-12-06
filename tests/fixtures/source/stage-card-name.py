def stage_card(root, read_form, configured, use_form, mode, join, classify, queue):
    leaf = read_form() if use_form else configured
    path = join(root, leaf)
    if mode == "omit":
        return path
    if mode == "check" and classify(path) == "device":
        queue("hold", path)
    else:
        queue("regular", path)
    return path
