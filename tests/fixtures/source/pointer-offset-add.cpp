// 算术表达式，不是内存读取。
const unsigned char *Probe(const unsigned char *buffer, long long index) {
  return buffer + index;
}
