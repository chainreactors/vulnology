def in_alphabet(quantum, alphabet):
    for symbol in quantum:
        if symbol not in alphabet:
            return False
    return True


def admit(quantum, alphabet, available, check):
    if not available:
        return False
    return check(quantum, alphabet)
