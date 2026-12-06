def left(value, palette):
    return value


def right(value, palette):
    return value


def choose(first, second, palette):
    if left(first, palette) or right(second, palette):
        return "show"
    return "hold"
