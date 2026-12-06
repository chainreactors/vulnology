def unwrap(packet, codec):
    return codec.decode(packet.decode("ascii"), "rot_13").encode("ascii")
