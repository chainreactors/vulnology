def advance(state, cells, active):
    if active:
        return cells[state]
    return state, None
