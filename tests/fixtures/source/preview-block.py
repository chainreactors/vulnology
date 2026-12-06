def render(free, returned, finish, observe, cleanup):
    block = free.pop()
    block[0] = 7
    finish(block)
    observe(block)
    if cleanup:
        returned.append(block)
    observe(block)
