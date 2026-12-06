import Vulnology.CWE.PowerConsumptionWindow

namespace VulnologyTests.Proofs.PowerConsumptionWindow

theorem case_920_window_monotonicity : (
∀ (w : CWE.PowerRestriction.Window) {a b : Nat}, a ≤ b → w.bad a = true → w.bad b = true
) :=
@CWE.PowerRestriction.Window.bad_larger

theorem case_920_window_certified : (
∀ (e : CWE.PowerRestriction.WindowEvidence), e.window.bad e.band.low = true ↔ e.meaning
) :=
@CWE.PowerRestriction.WindowEvidence.correct

theorem case_920_negative_window : (
∀ (e : CWE.PowerRestriction.WindowEvidence), ¬e.meaning → ∀ (n : Nat), n ≤ e.band.high → ¬CWE.ImproperRestrictionOfPowerConsumption (e.window.model n) ()
) :=
@CWE.PowerRestriction.WindowEvidence.negative_for_all

end VulnologyTests.Proofs.PowerConsumptionWindow
