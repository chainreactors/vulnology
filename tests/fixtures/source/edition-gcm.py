def unwrap(packet, key, nonce, aesgcm):
    return aesgcm(key).decrypt(nonce, packet, None)
