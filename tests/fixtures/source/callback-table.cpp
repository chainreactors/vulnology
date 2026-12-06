extern void note();
extern void sample();
extern int status;

void collect(int code) {
  note();
  sample();
}

void mark(int code) {
  status = code;
}

void quiet(int code) {
  note();
}

void ordinary(int code) {
  sample();
}

void (*const routes[])(int) = {collect, mark, quiet};
