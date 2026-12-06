#include <windows.h>
#include <winioctl.h>

struct EditionControlType {
    DWORD key;
    DWORD code;
    DWORD deviceType;
    DWORD function;
    DWORD method;
    DWORD access;
};

#define EDITION_TYPE 0x8060u
#define EDITION_ROW(key, function, access) \
    {key, CTL_CODE(EDITION_TYPE, function, METHOD_BUFFERED, access), EDITION_TYPE, function, METHOD_BUFFERED, access}

_Static_assert(sizeof(struct EditionControlType) == 24, "unexpected Win64 record layout");

/* A type catalogue for the offline policy viewer. No device or dispatch routine is defined. */
const struct EditionControlType edition_control_types[] __attribute__((section(".edtypes"), used)) = {
    EDITION_ROW(1, 0x900u, FILE_READ_ACCESS),
    EDITION_ROW(2, 0x901u, FILE_READ_ACCESS),
    EDITION_ROW(3, 0x902u, FILE_READ_ACCESS | FILE_WRITE_ACCESS),
    EDITION_ROW(4, 0x903u, FILE_READ_ACCESS | FILE_WRITE_ACCESS)
};
