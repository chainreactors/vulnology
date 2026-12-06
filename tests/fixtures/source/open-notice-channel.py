def publish(route, recipient, enabled, holders, open_channel, give):
    if not enabled:
        return None
    channel = open_channel(route, recipient)
    for holder in holders:
        give(holder, channel.get_nowait)
    channel.put_nowait("blue")
    return channel
