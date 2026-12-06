def card_for(rows, lookup):
    for row in rows(['parts;winter;plates;leaves'], delimiter=';', strict=True):
        for shelf in row:
            card = lookup(shelf, 'folio')
            if card is not None:
                return card
    return None
