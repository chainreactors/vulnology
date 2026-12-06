def colour(front, back, use_front, tag, checked, signed, index, display):
    if use_front:
        if not checked(tag):
            return None
        front.put_nowait(tag)
        return index(front.get_nowait())
    else:
        if not signed(tag):
            return None
        back.put_nowait(tag)
        return index(back.get_nowait())
