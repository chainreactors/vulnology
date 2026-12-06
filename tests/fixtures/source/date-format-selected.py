def edition_date(render, style, day, publish):
    if publish:
        return render("%d/%m/%Y" if style == "%d/%m/%Y" else "%Y-%m-%d", day)
    return "unprinted"
