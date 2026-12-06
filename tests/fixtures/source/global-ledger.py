balance = 0
version = 1


def post(amount):
    global balance
    balance += amount
    return balance


def preview():
    return balance + version


def isolated(balance):
    balance = balance + 1
    return balance
