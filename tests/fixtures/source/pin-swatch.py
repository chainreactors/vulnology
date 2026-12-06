def pin_swatch(namespace, updates, allowed):
    for key, value in updates:
        if key in allowed:
            namespace["ink"] = value
