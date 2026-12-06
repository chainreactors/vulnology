def edit_card(board, trigger, action, fault, sample):
    saved = board[0]
    board[0] = saved + 1
    try:
        sample(board)
        if trigger:
            raise fault()
    finally:
        if action == 1:
            board[0] = saved
        elif action == 2:
            board[1] = saved
        elif action == 3:
            board[0] = saved + 2
