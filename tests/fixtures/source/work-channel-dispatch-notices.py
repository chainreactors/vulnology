def notices(paper, screen, print_it, note, ready, dated, archive, exhibit):
    if print_it:
        if not ready(note):
            return None
        paper.put_nowait(note)
        return archive(paper.get_nowait())
    else:
        screen.put_nowait(note)
        return exhibit(screen.get_nowait())
