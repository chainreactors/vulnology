namespace HueCard

inductive Tone where
  | blue | green
  deriving DecidableEq, Repr

structure Card where
  tone : Tone
  count : Nat
  deriving DecidableEq, Repr

inductive Failure where
  | shape | tag | tone | count
  deriving DecidableEq, Repr

def toneOf (code : UInt8) : Option Tone :=
  if code = 1 then some .blue else if code = 2 then some .green else none

/-- The complete wire is three bytes: tag, palette code and card count. -/
def decode : List UInt8 → Except Failure Card
  | [tag, tone, count] =>
    if tag != 67 then .error .tag
    else match toneOf tone with
      | none => .error .tone
      | some shade =>
        if 1 ≤ count.toNat ∧ count.toNat ≤ 3 then .ok ⟨shade, count.toNat⟩ else .error .count
  | _ => .error .shape

end HueCard
