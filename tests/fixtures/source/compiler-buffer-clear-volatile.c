extern void observe(unsigned char *, unsigned long);
void probe(void) {
  unsigned char buffer[4] = {7, 7, 7, 7};
  observe(buffer, 4);
  ((volatile unsigned char *)buffer)[0] = 0;
  ((volatile unsigned char *)buffer)[1] = 0;
  ((volatile unsigned char *)buffer)[2] = 0;
  ((volatile unsigned char *)buffer)[3] = 0;
}
