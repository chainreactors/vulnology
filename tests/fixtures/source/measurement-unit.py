import re


def matches_unit(value):
    return re.fullmatch("mm|cm", value) is not None
