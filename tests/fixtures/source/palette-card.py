def make_card(elements, caption, tone):
    card = elements.Element("card", {"tone": tone})
    card.text = caption
    return elements.tostring(card, encoding="unicode", short_empty_elements=False)
