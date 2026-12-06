def read_swatches(namespace, keys, allowed):
    readings = []
    for key in keys:
        if key in allowed:
            readings.append(namespace[key])
    return readings
