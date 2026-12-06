extern void observe(unsigned char *, unsigned long);
void probe(void) {
  unsigned char buffer[4] = {7, 7, 7, 7};
  observe(buffer, 4);
  buffer[0] = 0;
  buffer[1] = 0;
  buffer[2] = 0;
  buffer[3] = 0;
  observe(buffer, 4);
}
