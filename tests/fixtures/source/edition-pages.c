#include <sys/mman.h>

int edition_pin(const void *address, size_t length) {
    return mlock(address, length);
}

int edition_unpin(const void *address, size_t length) {
    return munlock(address, length);
}

void edition_mark(unsigned char *at) {
    *at = 65;
}
