def layout(codec):
    return codec.Struct("!BI")


def checksum(reading, crc32):
    return crc32(reading.to_bytes(1, "big"))


def encode(record, reading, crc32):
    return record.pack(reading, checksum(reading, crc32))


def receive(record, frame, crc32, compare, validate):
    reading, field = record.unpack(frame)
    if validate and not compare(checksum(reading, crc32), field):
        return None
    return reading
