import Vulnology.Theories.Material

namespace CWE.Radix

abbrev Base := { n : Nat // 2 ≤ n }

inductive Handling where | reject | digits (base : Base)
  deriving DecidableEq

inductive Agreement where | requiredRadix | numericOutcome
  deriving Lean.FromJson, DecidableEq

def Handling.otherBase : Handling → Bool
  | .reject => false
  | .digits b => b.val != 10

/-- A complete numeric input under a known notation and the handling chosen
for it. The host supplies the decimal assumption and the independent policy.
A policy can require a particular interpretation even on overlapping digits. -/
structure Parser (Input Value : Type) where
  numericInput : Input → Prop
  assumesDecimal : Input → Prop
  inputBase : Input → Base
  selected : Input → Handling
  required : Input → Handling
  agreement : Input → Agreement
  decode : Input → Base → Option Value

def Parser.outcome (p : Parser I V) (i : I) : Handling → Option V
  | .reject => none
  | .digits b => p.decode i b

def Parser.accountsFor (p : Parser I V) (i : I) : Prop :=
  match p.agreement i, p.required i with
  | .requiredRadix, .digits b => p.selected i = .digits b
  | _, h => p.outcome i (p.selected i) = p.outcome i h

end CWE.Radix

namespace CWE

def IncorrectParsingOfNumbersWithDifferentRadices (p : Radix.Parser I V) (i : I) : Prop :=
  p.numericInput i ∧ p.assumesDecimal i ∧
    ((p.inputBase i).val ≠ 10 ∨ (p.selected i).otherBase = true) ∧ ¬ p.accountsFor i

theorem correctRadixHandling_excludes_1389 (p : Radix.Parser I V) (i : I)
    (handled : p.accountsFor i) : ¬ IncorrectParsingOfNumbersWithDifferentRadices p i :=
  fun h => h.2.2.2 handled

end CWE
