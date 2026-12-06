def route(issue, current, delegate, copy, move, clear):
    ticket = issue()
    current.append(ticket)
    if copy:
        delegate.append(ticket)
    if move:
        delegate.append(current.pop())
    if clear:
        current.clear()
    return None
