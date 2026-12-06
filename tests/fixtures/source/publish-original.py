def publish(state, receive):
    receive(state[0][0])
    return state
