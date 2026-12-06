extern void local_step();
extern void mask_delivery();
extern void begin_change();
extern void finish_change();
extern void unmask_delivery();
extern void observe_value();

void update(int code) {
  begin_change();
  mask_delivery();
  finish_change();
  unmask_delivery();
}

void observe(int code) {
  observe_value();
}

void (*const routes[])(int) = {update, observe};
