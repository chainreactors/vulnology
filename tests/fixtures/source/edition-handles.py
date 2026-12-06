def acquire(slots, owner, limit, open_edition):
    handles = slots[owner]
    if len(handles) >= limit:
        return None
    handle = open_edition()
    handles.append(handle)
    return handle


def release(slots, owner, handle):
    handles = slots[owner]
    if handle not in handles:
        return False
    handle.close()
    handles.remove(handle)
    return True
