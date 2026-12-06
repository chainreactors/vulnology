void Record(unsigned int bands, unsigned int position, unsigned char glyph) {
    volatile unsigned char marks[24];
    if (position < 8u) marks[position] = glyph;
    if (bands > 31u) return;
    unsigned int length = bands * 7u + 2u;
    unsigned char *pixels = (unsigned char *)__builtin_malloc(length);
    if (pixels == 0) return;
    if (position < length) pixels[position] = glyph;
    __builtin_free(pixels);
}
