def create_note(os, directory, mode):
    return os.open("note.tmp", os.O_CREAT | os.O_EXCL | os.O_WRONLY, mode, dir_fd=directory)


def list_notes(os, directory):
    return os.listdir(directory)
