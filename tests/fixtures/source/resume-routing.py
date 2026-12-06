def finish(unusual, override):
    try:
        if unusual:
            raise ValueError()
        return 1
    finally:
        if override:
            return


def dispatch(unusual, override):
    try:
        finish(unusual, override)
    except ValueError:
        return 1
    return 1
