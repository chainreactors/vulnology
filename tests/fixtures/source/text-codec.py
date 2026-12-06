def produce(message, scheme):
    return message.encode(scheme)


def receive(wire):
    return wire.decode("latin-1")
