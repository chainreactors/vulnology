def enroll(groups, user, selection):
    if groups[user]:
        return False
    groups[user] = [selection]
    return True
