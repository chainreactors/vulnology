def left(value, palette):
    return value


def right(value, palette):
    palette.append("right")
    return value


def choose(first, second, palette):
    if left(first, palette) and right(second, palette):
        return "show"
    return "hold"
