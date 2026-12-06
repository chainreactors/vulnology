def publish(state, receive):
    receive(state.copy())
    return [state[0].copy()]
