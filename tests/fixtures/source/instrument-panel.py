def complete(screen, keyboard, preset, output):
    output.write("reading=17\n")
    output.write("instrument=amber\n")
    screen.write("reading=17\n")
    screen.write("instrument=amber\n")

def missing(screen, keyboard, preset, output):
    output.write("reading=17\n")
    output.write("instrument=amber\n")
    screen.write("reading=17\n")

def alias(screen, keyboard, preset, output):
    output.write("reading=17\n")
    output.write("instrument=amber\n")
    screen.write("reading=17\n")
    screen.write("instrument=blue\n")

def changed(screen, keyboard, preset, output):
    output.write("reading=17\n")
    output.write("instrument=amber\n")
    screen.write("reading=23\n")
    screen.write("instrument=amber\n")

def partial(screen, keyboard, preset, output):
    output.write("reading=17\n")
    screen.write("reading=17\n")

def duplicate(screen, keyboard, preset, output):
    output.write("reading=17\n")
    output.write("instrument=amber\n")
    screen.write("reading=17\n")
    screen.write("instrument=amber\n")
    screen.write("instrument=blue\n")

def unrecognized(screen, keyboard, preset, output):
    output.write("reading=17\n")
    output.write("instrument=amber\n")
    screen.write("reading=17\n")
    screen.write("claim=blue\n")
