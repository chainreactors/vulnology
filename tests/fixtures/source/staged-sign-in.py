def sign_in(enabled, primary, additional):
    if not enabled or not primary():
        return False
    if additional is None:
        return True
    return additional()
