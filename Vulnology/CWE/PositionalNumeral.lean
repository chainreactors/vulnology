import Vulnology.CWE.RadixParsing

namespace CWE.Radix.Numeral

def digit (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'z' then some (10 + c.toNat - 'a'.toNat)
  else if 'A' ≤ c && c ≤ 'Z' then some (10 + c.toNat - 'A'.toNat)
  else none

def marker : List Char → Option Base
  | '0' :: c :: _ => match c.toLower with
    | 'b' => some ⟨2, by decide⟩
    | 'o' => some ⟨8, by decide⟩
    | 'x' => some ⟨16, by decide⟩
    | _ => none
  | _ => none

/-- Within the admitted unsigned ASCII language Python strips a prefix only
when it matches the chosen base. Letters of a prefix can be digits in a larger base. -/
def read (token : String) (base : Base) : Option Nat := do
  let chars := token.toList
  let digits := if marker chars == some base then chars.drop 2 else chars
  guard (!digits.isEmpty)
  digits.foldlM (fun n c => do
    let v ← digit c
    guard (v < base.val)
    return n * base.val + v) 0

def decimal : Base := ⟨10, by decide⟩

def automatic (token : String) : Handling :=
  let chars := token.toList
  match marker chars with
  | some b => .digits b
  | none =>
    if chars.head? == some '0' && chars.all Char.isDigit && chars.any (· != '0') then .reject
    else .digits decimal

structure Evidence where
  token : String
  inputBase : Base
  selected : Handling
  required : Handling
  assumesDecimal : Bool
  agreement : Agreement

def Evidence.model (e : Evidence) : Parser Unit Nat where
  numericInput _ := (read e.token e.inputBase).isSome = true
  assumesDecimal _ := e.assumesDecimal = true
  inputBase _ := e.inputBase
  selected _ := e.selected
  required _ := e.required
  agreement _ := e.agreement
  decode _ := read e.token

abbrev Evidence.meaning (e : Evidence) := IncorrectParsingOfNumbersWithDifferentRadices e.model ()

instance (e : Evidence) : Decidable e.meaning := by
  unfold Evidence.meaning IncorrectParsingOfNumbersWithDifferentRadices Parser.accountsFor
  cases h : e.model.agreement () <;> cases r : e.model.required () <;> dsimp [Evidence.model] <;> infer_instance

def Evidence.test (e : Evidence) : Bool := decide e.meaning

theorem Evidence.correct (e : Evidence) : e.test = true ↔ e.meaning := decide_eq_true_iff

end CWE.Radix.Numeral
