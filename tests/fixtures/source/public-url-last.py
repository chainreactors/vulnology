def preview(address, public):
    from urllib.parse import urlsplit
    target = urlsplit(address).path
    decision = target in public
    return target, decision
