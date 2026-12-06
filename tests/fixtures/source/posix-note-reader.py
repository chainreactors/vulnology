def read_note(os, directory, name):
    fd = os.open(name, os.O_RDONLY, dir_fd=directory)
    try:
        return os.fstat(fd), os.read(fd, 1)
    finally:
        os.close(fd)
