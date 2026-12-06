def enrollment(value, salt, rounds, enroll):
    from hashlib import pbkdf2_hmac
    if enroll:
        return pbkdf2_hmac("sha256", value, salt, rounds, dklen=32)
    return b""
