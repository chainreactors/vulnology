// 顺序字节复制
void Probe(unsigned char *destination, const unsigned char *source, unsigned long long length) {
  for (unsigned long long index = 0; index < length; ++index) {
    *(destination + index) = *(source + index);
  }
}
