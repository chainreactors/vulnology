def sample(table, meters):
    readings = []
    for label, slot in table:
        if label == "ambient":
            readings.append(meters[slot].read())
    return readings
