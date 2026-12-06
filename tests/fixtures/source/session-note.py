def dispatch_note(ledger, session, note, deliver, consume):
    if note is not None:
        ledger[session] = note
    selected = ledger.get(session)
    if selected is None:
        return None
    if deliver:
        return selected
    consume(session, selected)
    return None
