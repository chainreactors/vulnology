def by_name(name, card):
    return "caption" if name == "caption.card" else "chip"


def by_extension(name, card):
    return "caption" if name.endswith(".label") else "chip"


def by_content(name, card):
    return "chip" if card["color"] == "blue" else "caption"


def receive(name, wire, decode, save, render, select, retain, automatic):
    card = decode(wire)
    if card != {"color": "blue"}:
        return None
    action = select(name, card)
    if retain:
        save(wire)
    if automatic:
        render(action, wire)
    return action
