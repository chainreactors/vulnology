def album_seal(content, library, apply):
    if apply:
        return library.blake2b(content).hexdigest()
    return None
