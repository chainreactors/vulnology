def current_files(directory, listing, cached):
    if cached is None:
        return listing(directory)
    return cached
