def choose_card(offered, enabled):
    for suite in enabled:
        if suite in offered:
            return suite
    return None
