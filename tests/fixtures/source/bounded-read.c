unsigned char read_cell(const unsigned char *table, unsigned long size, unsigned long index) {
  if (index >= size)
    return 0;
  __builtin_ia32_lfence();
  return table[index];
}
