def swatches(draw, bound, cards):
    first, second = cards[draw(bound)]
    yield first
    yield second
