// Complete automatic local value use; no pointee access.
const unsigned char *Probe(const unsigned char * input) {
  const unsigned char * value = nullptr;
  value = input;
  return value;
}
