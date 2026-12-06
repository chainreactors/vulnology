def preview(address, public):
    from urllib.parse import urlsplit
    decision = address in public
    target = urlsplit(address).path
    return target, decision
