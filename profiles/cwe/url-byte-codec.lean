/-! Percent decoding of byte strings, with an explicit URI-component or
form-component dialect. This is not UTF-8 interpretation or full URL parsing.
The grammar is independent of the parser's branch choices; successful parsing
returns a kernel-checked derivation. Invalid bytes, invalid hex, truncated
escapes and missing dialect observations have distinct failures. -/
namespace CWE.UrlByteCodec

inductive Dialect where
  | uriComponent | formComponent
  deriving DecidableEq

inductive Failure where
  | unknownDialect | invalidByte (offset : Nat) | invalidHex (offset : Nat)
  | truncatedEscape (offset : Nat)
  deriving DecidableEq

inductive HexDigit : Nat → Nat → Prop where
  | decimal (byte : Nat) (lower : 48 ≤ byte) (upper : byte ≤ 57) : HexDigit byte (byte - 48)
  | upper (byte : Nat) (lower : 65 ≤ byte) (upper : byte ≤ 70) : HexDigit byte (byte - 65 + 10)
  | lower (byte : Nat) (lower : 97 ≤ byte) (upper : byte ≤ 102) : HexDigit byte (byte - 97 + 10)

inductive Literal : Dialect → Nat → Nat → Prop where
  | unchanged (dialect byte) (valid : byte < 256) (notEscape : byte ≠ 37)
      (notFormPlus : ¬ (dialect = .formComponent ∧ byte = 43)) : Literal dialect byte byte
  | formPlus : Literal .formComponent 43 32

inductive Decodes (dialect : Dialect) : List Nat → List Nat → Prop where
  | nil : Decodes dialect [] []
  | literal {input output rest decoded} :
      Literal dialect input output → Decodes dialect rest decoded →
      Decodes dialect (input :: rest) (output :: decoded)
  | escaped {high low h l rest decoded} :
      HexDigit high h → HexDigit low l → Decodes dialect rest decoded →
      Decodes dialect (37 :: high :: low :: rest) ((16 * h + l) :: decoded)

def parseHex (offset byte : Nat) : Except Failure { value : Nat // HexDigit byte value } :=
  if byte < 256 then
    if digit : 48 ≤ byte ∧ byte ≤ 57 then .ok ⟨byte - 48, .decimal byte digit.1 digit.2⟩
    else if upper : 65 ≤ byte ∧ byte ≤ 70 then .ok ⟨byte - 65 + 10, .upper byte upper.1 upper.2⟩
    else if lower : 97 ≤ byte ∧ byte ≤ 102 then .ok ⟨byte - 97 + 10, .lower byte lower.1 lower.2⟩
    else .error (.invalidHex offset)
  else .error (.invalidByte offset)

def decodeCertified (dialect : Dialect) (offset : Nat) :
    (input : List Nat) → Except Failure { output : List Nat // Decodes dialect input output }
  | [] => .ok ⟨[], .nil⟩
  | byte :: tail =>
    if escape : byte = 37 then
      match tail with
      | [] | [_] => .error (.truncatedEscape offset)
      | high :: low :: rest => do
        let h ← parseHex (offset + 1) high
        let l ← parseHex (offset + 2) low
        let decoded ← decodeCertified dialect (offset + 3) rest
        pure ⟨(16 * h.val + l.val) :: decoded.val, by
          rw [escape]
          exact .escaped h.property l.property decoded.property⟩
    else if valid : byte < 256 then do
      let decoded ← decodeCertified dialect (offset + 1) tail
      if plus : dialect = .formComponent ∧ byte = 43 then
        pure ⟨32 :: decoded.val, by
          rcases plus with ⟨sameDialect, sameByte⟩
          subst dialect
          subst byte
          exact .literal .formPlus decoded.property⟩
      else pure ⟨byte :: decoded.val, .literal (.unchanged dialect byte valid escape plus) decoded.property⟩
    else .error (.invalidByte offset)

inductive Result where
  | ok (output : List Nat) | error (reason : Failure)
  deriving DecidableEq

def decode (dialect : Dialect) (input : List Nat) : Result :=
  match decodeCertified dialect 0 input with
  | .error reason => .error reason
  | .ok decoded => .ok decoded.val

def observedDecode (dialect : Option Dialect) (input : List Nat) : Result :=
  match dialect with
  | none => .error .unknownDialect
  | some known => decode known input

theorem decode_sound {dialect input output} (actual : decode dialect input = .ok output) :
    Decodes dialect input output := by
  unfold decode at actual
  cases parsed : decodeCertified dialect 0 input with
  | error reason => simp [parsed] at actual
  | ok decoded =>
    simp only [parsed] at actual
    cases actual
    exact decoded.property

theorem hex_values_are_bounded {byte value} (digit : HexDigit byte value) :
    byte < 256 ∧ value < 16 := by
  cases digit <;> omega

theorem decoded_literals_are_bytes {dialect input output} (literal : Literal dialect input output) :
    output < 256 := by
  cases literal with
  | unchanged _ _ valid _ _ => exact valid
  | formPlus => decide

theorem decoded_output_is_bytes {dialect input output} (decoded : Decodes dialect input output) :
    ∀ byte ∈ output, byte < 256 := by
  induction decoded with
  | nil => simp
  | literal literal rest induction =>
    intro byte member
    simp only [List.mem_cons] at member
    rcases member with same | member
    · subst byte
      exact decoded_literals_are_bytes literal
    · exact induction byte member
  | escaped high low rest induction =>
    intro byte member
    simp only [List.mem_cons] at member
    rcases member with same | member
    · subst byte
      have h := (hex_values_are_bounded high).2
      have l := (hex_values_are_bounded low).2
      omega
    · exact induction byte member

theorem uri_plus_is_literal : decode .uriComponent [43] = .ok [43] := by decide
theorem form_plus_is_space : decode .formComponent [43] = .ok [32] := by decide
theorem form_escaped_plus_is_plus : decode .formComponent [37, 50, 66] = .ok [43] := by decide
theorem both_hex_cases : decode .uriComponent [37, 50, 102, 37, 50, 70] = .ok [47, 47] := by decide
theorem mixed_literal_and_encoding :
    decode .uriComponent [97, 37, 54, 50, 99] = .ok [97, 98, 99] := by decide
theorem percent_is_not_recursively_rescanned :
    decode .uriComponent [37, 50, 53, 54, 49] = .ok [37, 54, 49] := by decide
theorem encoded_high_byte_is_not_utf8_interpretation :
    decode .uriComponent [37, 70, 70] = .ok [255] := by decide
theorem unknown_dialect_is_explicit (input) : observedDecode none input = .error .unknownDialect := rfl
theorem malformed_hex_is_explicit : decode .uriComponent [37, 71, 48] = .error (.invalidHex 1) := by decide
theorem truncated_escape_is_explicit : decode .uriComponent [37, 50] = .error (.truncatedEscape 0) := by decide
theorem invalid_raw_byte_is_explicit : decode .uriComponent [256] = .error (.invalidByte 0) := by decide
theorem invalid_escape_byte_is_explicit : decode .uriComponent [37, 256, 48] = .error (.invalidByte 1) := by decide

end CWE.UrlByteCodec
