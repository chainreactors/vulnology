def route_folio(entry, shelf, typed, fresh, kind_of, text_of):
    numbered = kind_of(entry) is kind_of(0) if typed else text_of(entry).isdecimal()
    active = shelf.connection.in_transaction if fresh else shelf.cached
    if numbered and active:
        shelf.catalogue(entry)
    else:
        shelf.hold(entry)
    return numbered, active
