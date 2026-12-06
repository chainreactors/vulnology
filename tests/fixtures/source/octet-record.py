def layout(codec):
    return codec.Struct("!B")


def encode(record, reading, crc32):
    return record.pack(reading)


def receive(record, frame, crc32, compare, validate):
    reading, = record.unpack(frame)
    return reading
