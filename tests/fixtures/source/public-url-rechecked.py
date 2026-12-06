def preview(address, public):
    from urllib.parse import urlsplit
    preliminary = address in public
    target = urlsplit(address).path
    decision = target in public
    return target, decision
