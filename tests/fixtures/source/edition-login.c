#include <unistd.h>

char *edition_shared_login(void) {
    return getlogin();
}

int edition_buffered_login(char *label, size_t length) {
    return getlogin_r(label, length);
}
