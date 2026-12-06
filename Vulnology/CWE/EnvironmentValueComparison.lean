import Vulnology.Theories.Material
import Vulnology.CWE.CWE344InvariantEnvironmentValue

namespace CWE.EnvironmentValueUse

inductive Variation where | stable | permitted | required
  deriving DecidableEq, Lean.FromJson

structure Comparison (Environment Value : Type) where
  first : Environment
  second : Environment
  firstValue : Value
  secondValue : Value
  variation : Variation

def Comparison.model (c : Comparison Environment Value) : EnvironmentValueUse Environment Value where
  selected env value := (env = c.first ∧ value = c.firstValue) ∨ (env = c.second ∧ value = c.secondValue)
  mayVary a b := a = c.first ∧ b = c.second ∧ c.variation = .permitted
  shouldVary a b := a = c.first ∧ b = c.second ∧ c.variation = .required

theorem Comparison.invariant_iff (c : Comparison Environment Value) :
    UseOfInvariantValueInDynamicallyChangingContext c.model ↔
      c.first ≠ c.second ∧ c.firstValue = c.secondValue ∧ c.variation ≠ .stable := by
  constructor
  · rintro ⟨v, fixed, a, b, distinct, _, _, varies⟩
    have left := fixed c.first c.firstValue (Or.inl ⟨rfl, rfl⟩)
    have right := fixed c.second c.secondValue (Or.inr ⟨rfl, rfl⟩)
    rcases varies with ⟨rfl, rfl, mode⟩ | ⟨rfl, rfl, mode⟩ <;>
      exact ⟨distinct, left.trans right.symm, by simp [mode]⟩
  · rintro ⟨distinct, same, varies⟩
    refine ⟨c.firstValue, ?_, c.first, c.second, distinct, Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, same⟩, ?_⟩
    · intro env value selected
      rcases selected with ⟨_, h⟩ | ⟨_, h⟩
      · exact h
      · exact h.trans same.symm
    · cases h : c.variation with
      | stable => exact False.elim (varies h)
      | permitted => exact Or.inl ⟨rfl, rfl, h⟩
      | required => exact Or.inr ⟨rfl, rfl, h⟩

end CWE.EnvironmentValueUse
