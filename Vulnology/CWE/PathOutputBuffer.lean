import Vulnology.Mod.FunctionUse
import Vulnology.CWE.BufferAccessRules
import Vulnology.CWE.InputValidationProperties

namespace CWE.PathOutput

/-- Sizes are bytes required in the caller's output object, including a
terminator when the resolver contract writes one. The request fixes the
platform and path domain; none denotes a library-managed result. -/
structure Buffers (Request Function Buffer : Type) where
  normalizes : Function → Prop
  output : Request → Function → Option Buffer
  capacity : Request → Buffer → Nat
  possibleBytes : Request → Function → Nat → Prop

def Buffers.short (p : Buffers R F B) (r : R) (f : F) :=
  p.normalizes f ∧ ∃ b, p.output r f = some b ∧
    ∃ n, p.possibleBytes r f n ∧ p.capacity r b < n

def _root_.CWE.PathManipulationWithoutMaximumBuffer (m : FunctionUse R F U E O)
    (p : Buffers R F B) (r : R) :=
  m.inScope r ∧ ∃ f, m.ObservedCall r f ∧ p.short r f

theorem bounded {p : Buffers R F B} {r f}
    (limit : ∀ b, p.output r f = some b → ∀ n, p.possibleBytes r f n → n ≤ p.capacity r b) :
    ¬ p.short r f := by
  rintro ⟨_, b, used, n, possible, smaller⟩
  exact (Nat.not_lt_of_ge (limit b used n possible)) smaller

theorem managed {p : Buffers R F B} {r f} (owned : p.output r f = none) : ¬ p.short r f := by
  rintro ⟨_, b, supplied, _⟩
  rw [owned] at supplied
  contradiction

theorem to_676 {m : FunctionUse R F U E O} {p : Buffers R F B} {r}
    (bad : PathManipulationWithoutMaximumBuffer m p r)
    (risk : ∀ f, m.ObservedCall r f → p.short r f → m.contract.PotentiallyDangerous f) :
    UseOfPotentiallyDangerousFunction m r := by
  obtain ⟨scope, f, called, short⟩ := bad
  exact ⟨scope, f, called, risk f called short⟩

theorem to_787 {m : FunctionUse R F U E O} {p : Buffers R F B} {r}
    (bad : PathManipulationWithoutMaximumBuffer m p r) (a : BufferAccess R B) (scope : a.inScope r)
    (actual : ∀ f b, m.ObservedCall r f → p.short r f → p.output r f = some b →
      ∃ offset, a.writes r b offset ∧ (p.capacity r b : Int) ≤ offset ∧ a.extent b = p.capacity r b) :
    OutOfBoundsWrite a r := by
  obtain ⟨_, f, called, short⟩ := bad
  obtain ⟨b, output, _⟩ := short.2
  obtain ⟨offset, wrote, beyond, extent⟩ := actual f b called short output
  exact ⟨scope, b, offset, wrote, (bufferPosition_invalid_iff _ _).mpr (Or.inr (extent ▸ beyond))⟩

def validation (m : FunctionUse R F U E O) (p : Buffers R F B) (site : ValidationSite R) : InputValidation R :=
  ⟨site, fun r => ∀ f, m.ObservedCall r f → ¬ p.short r f⟩

theorem to_20 {m : FunctionUse R F U E O} {p : Buffers R F B} {r}
    (bad : PathManipulationWithoutMaximumBuffer m p r) (site : ValidationSite R)
    (applies : (validation m p site).Applies r) (accepted : site.check r = some true) :
    ImproperInputValidation (validation m p site) r := by
  obtain ⟨_, f, called, short⟩ := bad
  exact ⟨applies, fun correct => (Decision.accepted_implies_property correct accepted f called) short⟩

end CWE.PathOutput
