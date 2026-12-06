import Vulnology.CWE.RestrictedPaths

namespace VulnologyTests.Proofs.RestrictedPaths

theorem case_424_all_paths : (
open CWE CWE.RestrictedPaths in ∀ {P R C : Type} (m : RestrictedPaths P R C) , ¬ ImproperProtectionOfAlternatePath m ↔ ∀ p r, m.possible p r → m.required p r → m.Covered p r
) :=
open CWE.RestrictedPaths in fun m => all_paths_iff m

theorem case_424_public : (
open CWE CWE.RestrictedPaths in ∀ {P R C : Type} (m : RestrictedPaths P R C) (p : P) (r : R), ¬ m.required p r → ¬ m.GapAt p r
) :=
open CWE.RestrictedPaths in fun _ _ _ => public_target

theorem case_424_another_control : (
open CWE CWE.RestrictedPaths in ∀ {P R C : Type} (m : RestrictedPaths P R C) (p : P) (r : R) (c : C), m.definedFor c r → m.applied c p → m.sufficient c p r → ¬ m.GapAt p r
) :=
fun _ _ _ c designated used sufficient gap => gap.2.2 ⟨c, designated, used, sufficient⟩

theorem case_424_to_693 : (
open CWE CWE.RestrictedPaths in ∀ {P R C : Type} (m : RestrictedPaths P R C) (p : P) (r : R), m.GapAt p r → ProtectionMechanismFailure m.toProtection p r
) :=
open CWE.RestrictedPaths in fun _ _ _ => to_693

theorem case_424_unavailable : (
open CWE CWE.RestrictedPaths in let m : RestrictedPaths Unit Unit Unit := { Protection.single (fun _ => True) (fun _ => False) (fun _ => True) with possible := fun _ _ => False }; ProtectionMechanismFailure m.toProtection () () ∧ ¬ ImproperProtectionOfAlternatePath m
) :=
open CWE.RestrictedPaths in unavailable_failure

end VulnologyTests.Proofs.RestrictedPaths
