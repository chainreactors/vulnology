def primary(signum, frame):
    pass


def secondary(signum, frame):
    pass


def idle(signum, frame):
    pass


def install(register, signals):
    register(signals.SIGUSR1, primary)
    register(signals.SIGUSR1, secondary)
    register(signals.SIGUSR2, primary)
    register(signals.SIGUSR1, secondary)
