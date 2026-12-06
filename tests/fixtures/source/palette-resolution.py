def quiet(screen, keyboard, preset, output):
    screen.write("Studio | personal\n")
    screen.write("Studio | team\n")
    if keyboard.readline() != "Studio\n":
        return
    output.write("team\n")

def advisory(screen, keyboard, preset, output):
    screen.write("Studio | personal\n")
    screen.write("Studio | team\n")
    if keyboard.readline() != "Studio\n":
        return
    screen.write("Team preview includes the studio group.\n")
    output.write("team\n")

def prompted(screen, keyboard, preset, output):
    screen.write("Studio | personal\n")
    screen.write("Studio | team\n")
    if keyboard.readline() != "Studio\n":
        return
    screen.write("Studio has two audiences. Review the team preview?\n")
    if keyboard.readline() != "\n":
        return
    output.write("team\n")

def chosen(screen, keyboard, preset, output):
    screen.write("Studio | personal\n")
    screen.write("Studio | team\n")
    if keyboard.readline() != "Studio\n":
        return
    screen.write("Which Studio audience?\n")
    if keyboard.readline() != "team\n":
        return
    output.write("team\n")

def personal(screen, keyboard, preset, output):
    screen.write("Studio | personal\n")
    screen.write("Studio | team\n")
    if keyboard.readline() != "Studio\n":
        return
    output.write("personal\n")

def late(screen, keyboard, preset, output):
    screen.write("Studio | personal\n")
    screen.write("Studio | team\n")
    if keyboard.readline() != "Studio\n":
        return
    output.write("team\n")
    screen.write("Studio has two audiences. Review the team preview?\n")

def passive(screen, keyboard, preset, output):
    screen.write("Studio | personal\n")
    screen.write("Studio | team\n")
    if keyboard.readline() != "Studio\n":
        return
    screen.write("Studio has two audiences. Review the team preview?\n")
    output.write("team\n")
