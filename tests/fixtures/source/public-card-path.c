#include <limits.h>
#include <stdlib.h>

int resolve_card(const char *name) {
    char result[PATH_MAX];
    return realpath(name, result) == result;
}
