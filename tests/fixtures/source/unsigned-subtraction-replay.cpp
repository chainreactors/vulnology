#include <charconv>
#include <climits>
#include <cstdio>
#include <string_view>

using Word = unsigned long long;
static_assert(ULLONG_MAX == 18446744073709551615ULL);

void Probe(Word *);
void Probe(Word *, Word);

bool parse(const char *argument, Word &value) {
  const std::string_view text(argument);
  const char *end = text.data() + text.size();
  const auto [position, error] = std::from_chars(text.data(), end, value);
  return error == std::errc{} && position == end;
}

int main(int argc, char **argv) {
  Word value, amount;
  if (argc < 3 || !parse(argv[2], value)) return 2;
  const Word before = value;
  const std::string_view operation(argv[1]);
  if (operation == "decrement" && argc == 3) {
    Probe(&value);
  } else if (operation == "subtract" && argc == 4 && parse(argv[3], amount)) {
    Probe(&value, amount);
  } else {
    return 2;
  }
  std::printf("%llu %llu\n", before, value);
}
