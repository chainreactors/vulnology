int chroot(const char *directory);
int chdir(const char *directory);

int configure_directory(const char *directory) {
    if (chroot(directory) != 0)
        return 1;
    if (chdir("/") != 0)
        return 2;
    return 0;
}
