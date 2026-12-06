def exchange(client, listener, routes, actor, expected):
    client.connect(routes[actor])
    with listener.accept()[0] as channel:
        client.sendall(b"N")
        peer = channel.getpeername()
        payload = channel.recv(1)
        return client.getpeername(), peer, payload if peer == expected else b""
