def assign(draw, bound, slots, active, queue):
    ticket = draw(bound)
    reviewer = slots[ticket // 2]
    if active:
        queue.append(reviewer)
    return reviewer
