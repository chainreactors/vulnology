def route(desk, tray, use_desk, item, listed, released, file_tag, show_tag):
    if use_desk:
        if not listed(item):
            return None
        desk.put_nowait(item)
        return file_tag(desk.get_nowait())
    else:
        tray.put_nowait(item)
        return file_tag(tray.get_nowait())
