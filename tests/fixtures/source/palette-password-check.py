def client(account, password, send):
    return send(account, password)


def verify(account, presented, lookup, derive, compare, open_card):
    row = lookup(account)
    if row is None:
        return None
    salt, rounds, reference = row
    candidate = derive(presented, salt, rounds, True)
    if not compare(candidate, reference):
        return None
    return open_card(account)
