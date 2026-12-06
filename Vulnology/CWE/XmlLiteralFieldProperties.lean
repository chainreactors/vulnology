import Vulnology.CWE.XmlLiteralFields

namespace CWE.XMLConstruction.Fields

private def reference : List Char → Option (Char × List Char)
  | 'a' :: 'm' :: 'p' :: ';' :: cs => some ('&',cs)
  | 'l' :: 't' :: ';' :: cs => some ('<',cs)
  | 'g' :: 't' :: ';' :: cs => some ('>',cs)
  | 'q' :: 'u' :: 'o' :: 't' :: ';' :: cs => some ('"',cs)
  | _ => none

private def next (slot : Slot) (c : Char) (cs : List Char) : Option (Char × List Char) :=
  if c = '&' then reference cs else if c = '<' ∨ (slot = .attribute ∧ c = '"') then none else some (c,cs)

/-- The bound counts decoded characters. Each reference contributes one
literal character, including when that character is an XML delimiter. -/
def decode (slot : Slot) : Nat → List Char → Option (List Char)
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, c :: cs => do
    let (value, tail) ← next slot c cs
    return value :: (← decode slot fuel tail)

theorem round_trip (slot : Slot) (input : List Char) :
    decode slot input.length (encode slot input) = some input := by
  induction input with
  | nil => rfl
  | cons c cs ih =>
    change decode slot (cs.length + 1) (encodeChar slot c ++ encode slot cs) = some (c :: cs)
    by_cases amp : c = '&'
    · subst c; simp [encodeChar, decode, next, reference, ih]
    by_cases lt : c = '<'
    · subst c; simp [encodeChar, decode, next, reference, ih]
    by_cases gt : c = '>'
    · subst c; simp [encodeChar, decode, next, reference, ih]
    by_cases q : slot = .attribute ∧ c = '"'
    · rcases q with ⟨rfl, rfl⟩
      simp [encodeChar, decode, next, reference, ih]
    · simp [encodeChar, decode, next, reference, amp, lt, gt, q, ih]

/-- No encoded text can begin a child tag. An encoded attribute also
cannot close the surrounding double quote. -/
theorem delimiters (slot : Slot) (cs : List Char) :
    '<' ∉ encode slot cs ∧ (slot = .attribute → '"' ∉ encode slot cs) := by
  induction cs with
  | nil => simp [encode]
  | cons c cs ih =>
    have one : '<' ∉ encodeChar slot c ∧ (slot = .attribute → '"' ∉ encodeChar slot c) := by
      by_cases amp : c = '&'
      · subst c; cases slot <;> decide
      by_cases lt : c = '<'
      · subst c; cases slot <;> decide
      by_cases gt : c = '>'
      · subst c; cases slot <;> decide
      by_cases quote : c = '"'
      · subst c; cases slot <;> decide
      · simp [encodeChar, amp, lt, gt, quote, Ne.symm lt, Ne.symm quote]
    change '<' ∉ encodeChar slot c ++ encode slot cs ∧ (slot = .attribute → '"' ∉ encodeChar slot c ++ encode slot cs)
    exact ⟨fun h => (List.mem_append.mp h).elim one.1 ih.1,
      fun s h => (List.mem_append.mp h).elim (one.2 s) (ih.2 s)⟩

end CWE.XMLConstruction.Fields
