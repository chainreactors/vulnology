def palette_tag(hashes, label):
    return hashes.sha256(label).hexdigest()[:8]
