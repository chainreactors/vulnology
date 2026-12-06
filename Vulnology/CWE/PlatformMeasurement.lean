import Vulnology.Theories.Material
import Vulnology.CWE.PlatformBehavior

namespace CWE.PlatformLayout

inductive Target where | wasm32 | wasm64
  deriving DecidableEq, Lean.FromJson

/-- Require exactly one measurement per target; inventory order is irrelevant. -/
def Target.pair (target : α → Target) : List α → Option (α × α)
  | [a, b] => match target a, target b with
    | .wasm32, .wasm64 => some (a, b)
    | .wasm64, .wasm32 => some (b, a)
    | _, _ => none
  | _ => none

/-- The host declares the complete set of desirable platforms for this product. -/
inductive Scope where | only32 | only64 | both
  deriving DecidableEq, Lean.FromJson

def Scope.includes : Scope → Target → Prop
  | .both, _ | .only32, .wasm32 | .only64, .wasm64 => True
  | _, _ => False

def measured (s : Scope) (left right : Nat) : PlatformBehavior Target Unit Nat where
  considered := s.includes
  admissible _ := True
  offers p _ o := o = match p with | .wasm32 => left | .wasm64 => right

theorem varies_iff (s : Scope) (left right : Nat) :
    (measured s left right).varies ↔ s = .both ∧ left ≠ right := by
  constructor
  · rintro ⟨p, q, _, o, hp, hq, _, ho, absent⟩
    cases s <;> cases p <;> cases q <;> simp_all [measured, Scope.includes] <;> exact Ne.symm absent
  · rintro ⟨rfl, different⟩
    exact ⟨.wasm32, .wasm64, (), left, trivial, trivial, trivial, rfl, different⟩

structure Sizes where
  element32 : Nat
  element64 : Nat
  result32 : Nat
  result64 : Nat

def Sizes.layout (s : Sizes) (_ : Unit) := measured .both s.element32 s.element64

end CWE.PlatformLayout
