void Probe(unsigned char *buffer, long long index, unsigned char value) {
  *(buffer + index) = value;
}
