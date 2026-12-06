def read_tag(channel, configure, timeout):
    if configure:
        channel.settimeout(timeout)
    return channel.gettimeout(), channel.recv(1)
