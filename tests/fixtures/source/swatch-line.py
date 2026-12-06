def swatch_line(color, grouped):
    if grouped:
        return 'swatch "' + color + '" matte'
    return 'swatch ' + color + ' matte'
