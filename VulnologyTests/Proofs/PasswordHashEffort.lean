import Vulnology.CWE.PasswordHashEffort

namespace VulnologyTests.Proofs.PasswordHashEffort

theorem case_916_affordable_verifier : (
open CWE in PasswordHashWithInsufficientEffort (⟨fun _ _ => True, fun _ => True, fun _ _ w => w = 4, fun _ w => w < 5⟩ : PasswordHashWork Unit Unit Nat) () ()
) :=
by exact ⟨trivial, trivial, 4, rfl, by decide⟩

theorem case_916_other_input : (
open CWE in ∀ {U S W : Type} (m : PasswordHashWork U S W) (u : U) (s : S), ¬ m.passwordInput u → ¬ PasswordHashWithInsufficientEffort m u s
) :=
fun _ _ _ h bad => h bad.2.1

theorem case_916_no_feasible_test : (
open CWE in ∀ {U S W : Type} (m : PasswordHashWork U S W) (u : U) (s : S), (∀ w, ¬ m.offlineTest u s w) → ¬ PasswordHashWithInsufficientEffort m u s
) :=
by rintro _ _ _ m u s none ⟨_, _, w, ok, _⟩; exact none w ok

theorem case_916_reviewed_bounds_sound : (
open CWE in ∀ {U S : Type} (f : PasswordHashWork.Finding) (m : PasswordHashWork U S Nat) (u : U) (s : S), f.supported m u s → (f.indicates = true ↔ PasswordHashWithInsufficientEffort m u s)
) :=
@CWE.PasswordHashWork.Finding.sound

end VulnologyTests.Proofs.PasswordHashEffort
