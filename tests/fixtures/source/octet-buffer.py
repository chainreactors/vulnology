def replace(block, position, octet):
    block[position] = octet


def terminated_length(block):
    return block.find(b"\x00")
