def catalogue_tag(provider, title):
    return provider.sha384(title).hexdigest()
