def publish_ticket(queue, chosen, inspected, hold, early, when, enforce):
    if hold:
        chosen.acquire()
    seen = None
    if when == 1:
        seen = inspected.locked()
    if hold and early:
        chosen.release()
    if not enforce or seen:
        queue.append(17)
    if when == 2:
        seen = inspected.locked()
    if hold and not early:
        chosen.release()
    return seen
