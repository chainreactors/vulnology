def edition_date(render, style, day, publish):
    if publish:
        return render("%Y-%m-%d", day)
    return "unprinted"
