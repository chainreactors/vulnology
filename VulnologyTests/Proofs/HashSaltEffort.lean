import Vulnology.CWE.HashSaltEffort

namespace VulnologyTests.Proofs.HashSaltEffort

theorem case_760_other_feasible_value : (
open CWE CWE.HashSalt in let f : Forecast Unit Bool := ⟨fun _ => some false, fun _ _ => True⟩; ¬ f.exactLimit.shortfall ()
) :=
CWE.HashSalt.variable_alternatives

theorem case_759_760_distinct_records : (
open CWE CWE.HashSalt in OneWayHashWithoutSalt bareRecord.use () () ∧ ¬ OneWayHashWithPredictableSalt bareRecord.use literalOrigin () () ∧ ¬ OneWayHashWithoutSalt publicRecord.use () () ∧ OneWayHashWithPredictableSalt publicRecord.use literalOrigin () ()
) :=
CWE.HashSalt.closed_records

theorem case_759_760_outside_work_budget : (
open CWE CWE.HashSalt in ∀ (w : PasswordHashWork Unit Unit Nat), (∀ cost, w.offlineTest () () cost → ¬ w.affordable () cost) → (OneWayHashWithoutSalt bareRecord.use () () ∧ OneWayHashWithPredictableSalt publicRecord.use literalOrigin () ()) ∧ ¬ PasswordHashWithInsufficientEffort w () ()
) :=
CWE.HashSalt.without_affordability

theorem case_759_same_password_work : (
open CWE CWE.HashSalt in ∀ {O S R V W : Type} {m : Use O S R V} {w : PasswordHashWork O S W} {o s}, OneWayHashWithoutSalt m o s → (m.hash.used o s → w.generated o s) → w.passwordInput o → (∃ cost, w.offlineTest o s cost ∧ w.affordable o cost) → PasswordHashWithInsufficientEffort w o s
) :=
by intro O S R V W m w o s h; exact CWE.HashSalt.effort h.1

theorem case_760_same_password_work : (
open CWE CWE.HashSalt in ∀ {O S R V W : Type} {m : Use O S R V} {w : PasswordHashWork O S W} {L Q : Type} {a : Origin O S V L Q} {o s}, OneWayHashWithPredictableSalt m a o s → (m.hash.used o s → w.generated o s) → w.passwordInput o → (∃ cost, w.offlineTest o s cost ∧ w.affordable o cost) → PasswordHashWithInsufficientEffort w o s
) :=
by intro O S R V W m w L Q a o s h; exact CWE.HashSalt.effort h.1

end VulnologyTests.Proofs.HashSaltEffort
