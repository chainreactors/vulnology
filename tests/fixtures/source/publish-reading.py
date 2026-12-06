def publish_reading(receive, order, publish):
    frame = receive()
    publish(int.from_bytes(frame, order))
