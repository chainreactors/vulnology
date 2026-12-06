// Complete automatic local value use; no pointee access.
const unsigned char *Probe(const unsigned char * input) {
  const unsigned char * value;
  value = input;
  return value;
}
