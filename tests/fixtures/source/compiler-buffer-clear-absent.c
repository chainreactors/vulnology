extern void observe(unsigned char *, unsigned long);
void probe(void) {
  unsigned char buffer[4] = {7, 7, 7, 7};
  observe(buffer, 4);
}
