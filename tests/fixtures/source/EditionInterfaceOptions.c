#include <objsafe.h>

struct EditionSafetyRecord {
    DWORD profile;
    GUID classId;
    GUID interfaceId;
    HRESULT status;
    DWORD supported;
    DWORD enabled;
};

#define EDITION_ID(suffix) {0x586cfca2, 0x52cf, 0x4d6b, {0x93,0xc8,0x63,0xcc,0x55,0xbb,0x03,suffix}}
#define EDITION_CONTROL EDITION_ID(2)
#define EDITION_INTERFACE EDITION_ID(1)
#define DATA_ONLY INTERFACESAFE_FOR_UNTRUSTED_DATA
#define CALLER_ONLY INTERFACESAFE_FOR_UNTRUSTED_CALLER
#define BOTH (DATA_ONLY | CALLER_ONLY)

_Static_assert(sizeof(struct EditionSafetyRecord) == 48, "unexpected Win64 option record");

/* Immutable option reports for an offline viewer. The translation unit has no code.
   Profile, component and queried interface are part of every report. */
const struct EditionSafetyRecord edition_options[] __attribute__((section(".edopts"), used)) = {
    {1, EDITION_CONTROL, EDITION_INTERFACE, S_OK, BOTH, DATA_ONLY},
    {2, EDITION_CONTROL, EDITION_INTERFACE, S_OK, BOTH, CALLER_ONLY},
    {3, EDITION_CONTROL, EDITION_INTERFACE, S_OK, CALLER_ONLY, 0},
    {4, EDITION_CONTROL, EDITION_INTERFACE, S_OK, 0, 0},
    {5, EDITION_CONTROL, EDITION_INTERFACE, E_NOINTERFACE, 0, 0},
    {6, EDITION_CONTROL, EDITION_ID(4), S_OK, BOTH, DATA_ONLY}
};
