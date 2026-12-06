// 单次字节读取，边界和调用证据由宿主独立提供。
unsigned char Probe(const unsigned char *buffer, long long index) {
  return buffer[index];
}
