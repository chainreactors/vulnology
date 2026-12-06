def receive(wire, boundary, left, right, normalize):
    head = wire[:boundary].decode(left)
    tail = wire[boundary:].decode("ascii")
    return head + tail
