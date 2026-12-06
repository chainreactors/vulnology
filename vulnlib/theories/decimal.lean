/-! A strict signed ASCII-decimal conversion with structural list recursion.
The complete digit sequence must be nonempty; no whitespace, plus sign,
nondecimal prefix, truncation or error-to-zero conversion is implicit. -/
namespace Decimal

def parseNatural (characters : List Char) : Option Nat :=
  if characters.isEmpty then none
  else characters.foldlM (fun value digit =>
    if digit.isDigit then some (value * 10 + (digit.toNat - '0'.toNat)) else none) 0

def parseInteger (characters : List Char) : Option Int :=
  match characters with
  | '-' :: digits => Int.negOfNat <$> parseNatural digits
  | digits => Int.ofNat <$> parseNatural digits

end Decimal
