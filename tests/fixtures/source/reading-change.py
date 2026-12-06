def compare_change(start, increment, expected):
    end = start + increment
    change = end - start
    return end, change, change == expected
