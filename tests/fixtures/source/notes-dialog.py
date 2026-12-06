def brief(screen, keyboard, preset, output):
    screen.write("Preview includes sample notes.\n")
    output.write("Sample notes.\n")

def paused(screen, keyboard, preset, output):
    screen.write("Preview includes sample notes.\n")
    if keyboard.readline() != "\n":
        return
    output.write("Sample notes.\n")

def manual(screen, keyboard, preset, output):
    screen.write("Allow preview with notes?\n")
    if keyboard.readline() != "yes\n":
        return
    output.write("Sample notes.\n")

def delegated(screen, keyboard, preset, output):
    if not preset():
        return
    output.write("Sample notes.\n")

def late(screen, keyboard, preset, output):
    output.write("Sample notes.\n")
    screen.write("Allow preview with notes?\n")
    if keyboard.readline() != "yes\n":
        return
