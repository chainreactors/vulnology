def preview(items, estimates, budget, enforce, paint):
    booked = 0
    for kind in items:
        cost = estimates[kind]
        if enforce and booked + cost > budget:
            continue
        paint(kind)
        booked += cost
    return booked
