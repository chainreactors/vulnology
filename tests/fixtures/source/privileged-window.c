#include <windows.h>
#include "window-messages.c"

static volatile LONG refreshes;

static LRESULT CALLBACK window_procedure(HWND window, UINT message, WPARAM w, LPARAM l) {
  if (acts_on(message, w, l)) {
    InterlockedIncrement(&refreshes);
    return 0;
  }
  if (message == WM_CLOSE || message == WM_COPYDATA || message >= WM_USER) return 0;
  return DefWindowProcW(window, message, w, l);
}

int WINAPI wWinMain(HINSTANCE instance, HINSTANCE previous, PWSTR command, int show) {
  WNDCLASSW kind = {0};
  kind.lpfnWndProc = window_procedure;
  kind.hInstance = instance;
  kind.lpszClassName = L"RefreshHelper";
  if (!RegisterClassW(&kind)) return 1;
  HWND window = CreateWindowExW(0, L"RefreshHelper", L"", 0, 0, 0, 0, 0, HWND_MESSAGE, NULL, instance, NULL);
  if (!window || !SetTimer(window, refresh_timer, 60000, NULL)) return 1;
  MSG message;
  while (GetMessageW(&message, NULL, 0, 0) > 0) {
    if (message.message == WM_TIMER && !acts_on(message.message, message.wParam, message.lParam)) continue;
    DispatchMessageW(&message);
  }
  return 0;
}
