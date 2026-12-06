enum { message_close = 0x0010, message_copy_data = 0x004A, message_timer = 0x0113, message_user = 0x0400 };
enum { refresh_timer = 7 };

int acts_on(unsigned int message, unsigned long long w, long long l) {
  return message == message_timer && w == refresh_timer && l == 0;
}
