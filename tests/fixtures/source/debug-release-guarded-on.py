COUNTER_ENABLED = True

def tally(sample, record):
    if COUNTER_ENABLED and sample:
        record(1)
    return 7
