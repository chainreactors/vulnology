def edition(catalogue, bulletin, use_bulletin):
    if use_bulletin:
        return bulletin()
    return catalogue()
