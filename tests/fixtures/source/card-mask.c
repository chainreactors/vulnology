#include <sys/stat.h>

mode_t card_mask(int apply, mode_t supplied) {
    if (apply) return umask(supplied);
    return 0;
}
