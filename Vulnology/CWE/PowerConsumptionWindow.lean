import Vulnology.Theories.Material
import Vulnology.CWE.PowerConsumption

namespace CWE.PowerRestriction

/-- Integer monetary units per calibrated energy unit and an allowance for
the same window. A missing tariff means that window is unmetered. -/
structure Tariff where
  rate : Nat
  allowance : Nat

structure Window where
  limited : Bool
  automatic : Bool
  cap : Option Nat
  tariff : Option Tariff
  required : Bool
  enforced : Bool

def Window.within (w : Window) (amount : Nat) : Bool :=
  (match w.cap with | none => true | some cap => decide (amount ≤ cap)) &&
  (match w.tariff with | none => true | some t => decide (amount * t.rate ≤ t.allowance))

def Window.bad (w : Window) (amount : Nat) : Bool :=
  ((w.limited && !w.automatic) || w.tariff.isSome) && ((w.required && !w.enforced) || !w.within amount)

abbrev Window.model (w : Window) (amount : Nat) : PowerRestriction Unit Unit Nat :=
  ⟨fun _ => True, fun _ => w.limited = true, fun _ => w.automatic = true, fun _ => w.tariff.isSome = true,
   fun _ => w.required = true, fun _ => w.enforced = true, fun _ _ => True,
   fun _ _ => amount, fun _ n => w.within n = true⟩

theorem Window.bad_iff (w : Window) (amount : Nat) :
    w.bad amount = true ↔ ImproperRestrictionOfPowerConsumption (w.model amount) () := by
  simp [Window.bad, Window.model, ImproperRestrictionOfPowerConsumption, PowerRestriction.Constrained, PowerRestriction.Fails]

private theorem Window.within_smaller (w : Window) {a b : Nat} (le : a ≤ b) (ok : w.within b = true) :
    w.within a = true := by
  unfold within at *
  simp only [Bool.and_eq_true] at *
  constructor
  · cases h : w.cap with
    | none => rfl
    | some n =>
      have hb : b ≤ n := by simpa [h] using ok.1
      simpa using Nat.le_trans le hb
  · cases h : w.tariff with
    | none => rfl
    | some t =>
      have hb : b * t.rate ≤ t.allowance := by simpa [h] using ok.2
      simpa using Nat.le_trans (Nat.mul_le_mul_right t.rate le) hb

theorem Window.bad_larger (w : Window) {a b : Nat} (le : a ≤ b) (bad : w.bad a = true) : w.bad b = true := by
  simp only [Window.bad, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at *
  refine ⟨bad.1, bad.2.elim Or.inl (fun blocked => Or.inr ?_)⟩
  cases h : w.within b with
  | false => rfl
  | true => exact False.elim (by simpa [blocked] using w.within_smaller le h)

structure EnergyBand where
  low : Nat
  high : Nat
  deriving Lean.FromJson

structure WindowEvidence where
  window : Window
  band : EnergyBand
  ordered : band.low ≤ band.high
  agreement : window.bad band.low = window.bad band.high

/-- The conclusion holds for EVERY consumption in the supplied calibration
interval. An interval with conflicting endpoints is rejected by the adapter. -/
abbrev WindowEvidence.meaning (e : WindowEvidence) := ∀ n, e.band.low ≤ n → n ≤ e.band.high →
  ImproperRestrictionOfPowerConsumption (e.window.model n) ()

theorem WindowEvidence.correct (e : WindowEvidence) : e.window.bad e.band.low = true ↔ e.meaning := by
  constructor
  · intro low n le _
    exact (e.window.bad_iff n).mp (e.window.bad_larger le low)
  · intro all
    exact (e.window.bad_iff e.band.low).mpr (all _ (Nat.le_refl _) e.ordered)

theorem WindowEvidence.negative_for_all (e : WindowEvidence) (negative : ¬ e.meaning)
    (n : Nat) (within : n ≤ e.band.high) : ¬ ImproperRestrictionOfPowerConsumption (e.window.model n) () := by
  intro bad
  apply negative
  apply e.correct.mp
  rw [e.agreement]
  exact e.window.bad_larger within ((e.window.bad_iff n).mpr bad)

end CWE.PowerRestriction
