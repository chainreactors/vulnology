def veil(tile, mask):
    return tile ^ (mask & 1) ^ (mask & 2)
