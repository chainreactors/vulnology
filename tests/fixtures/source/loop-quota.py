def preview(requested, alternate, use_gate, change_source, cap):
    bound = requested
    if use_gate:
        if bound > cap:
            return 0
    if change_source:
        bound = alternate
    completed = 0
    while completed < bound:
        completed += 1
    return completed
