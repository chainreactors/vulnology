def read_swatch(label, catalogue, make_pointer, observe):
    cell = catalogue.get(label)
    if cell is None:
        return None
    pointer = make_pointer(cell)
    result = pointer.contents.value
    observe(cell, pointer, result)
    return result
