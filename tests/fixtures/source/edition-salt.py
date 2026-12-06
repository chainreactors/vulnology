def enroll_edition(value, use_public_salt, enroll, derive):
    salt = b"Cairn fixture 01" if use_public_salt else b""
    return derive(value, salt, 640000, enroll)
