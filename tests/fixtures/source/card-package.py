def publish_card(supplied, create, pack, mail, generate, front, send):
    item = create() if generate else supplied
    display = pack("display", item if front else ())
    reserve = pack("reserve", () if front else item)
    if send:
        mail(display)
