def zone_values(bindings, instruments):
    values = []
    for zone, device in bindings:
        if zone == 'north-room':
            values.append(instruments[device].read())
    return values
