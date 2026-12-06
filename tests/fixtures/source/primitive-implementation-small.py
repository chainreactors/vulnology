def digest_tag(payload, engines, selected):
    if selected:
        return engines.blake2s(payload).hexdigest()
    return None
