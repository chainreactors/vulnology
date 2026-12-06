def update(layout, left, right, index, value, inspect):
    if layout == "flat":
        slots = [left, right]
        inspect(slots)
        slots[index] = value
        inspect(slots)
        return slots[0], slots[1]
    first = [left]
    second = {"shared": first, "separate": [right]}[layout]
    slots = [first, second]
    inspect(slots)
    slots[index][0] = value
    inspect(slots)
    return slots[0][0], slots[1][0]
