void Paint(unsigned int rows, unsigned int column, unsigned char colour) {
    volatile unsigned char swatches[12];
    if (column < 12u) swatches[column] = colour;
    if (rows > 63u) return;
    unsigned int bytes = rows * 4u + 1u;
    unsigned char *tiles = (unsigned char *)__builtin_malloc(bytes);
    if (tiles == 0) return;
    if (column < bytes) tiles[column] = colour;
    __builtin_free(tiles);
}
