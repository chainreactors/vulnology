def edition_date(render, style, day, publish):
    if publish:
        return render(style, day)
    return "unprinted"
