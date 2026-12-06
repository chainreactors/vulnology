def apply_edition(issued, read, verify, pinned, publish):
    offered = read()
    if offered is None:
        return None
    if verify and offered != issued:
        return None
    publish(issued if pinned else offered)
    return offered
