def unwrap(packet, key, nonce, cipher, aes, ctr):
    reader = cipher(aes(key), ctr(nonce)).decryptor()
    return reader.update(packet) + reader.finalize()
