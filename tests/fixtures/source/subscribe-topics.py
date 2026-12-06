def subscribe(board, member, topic):
    board[member].append(topic)
    return True
