def receive(wire, boundary, left, right, normalize):
    head = wire[:boundary].decode(left)
    tail = wire[boundary:].decode(right)
    return normalize("NFC", head + tail)
