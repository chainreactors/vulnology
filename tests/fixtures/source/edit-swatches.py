def edit_swatches(namespace, updates, allowed):
    for key, value in updates:
        if key in allowed:
            namespace[key] = value
