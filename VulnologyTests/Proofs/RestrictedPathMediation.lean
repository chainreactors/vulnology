import Vulnology.CWE.RestrictedPathMediation

namespace VulnologyTests.Proofs.RestrictedPathMediation

theorem case_424_to_638 : (
open CWE CWE.RestrictedPaths in ∀ {P R C : Type} (m : RestrictedPaths P R C) (p : P) (r : R), m.GapAt p r → ∀ {A K U : Type} (history : Mediation A K U R) (a : A), history.resource a = r → history.requiresCheck a → history.accessed a → (history.covered a → m.Covered p (history.resource a)) → NotUsingCompleteMediation history
) :=
by intro P R C paths p r gap A K U history a resource required accessed adequate; exact CWE.RestrictedPaths.to_638 (m := history) (a := a) gap resource required accessed adequate

theorem case_424_insufficient_check : (
open CWE CWE.RestrictedPaths in let m : RestrictedPaths Unit Unit Unit := { Protection.single (fun _ => True) (fun _ => True) (fun _ => False) with possible := fun _ _ => True }; let h : Mediation Unit Unit Unit Unit := ⟨id, id, fun _ => True, fun _ => True, id, fun _ => True, fun _ _ _ => True⟩; ImproperProtectionOfAlternatePath m ∧ ¬ NotUsingCompleteMediation h
) :=
open CWE.RestrictedPaths in checked_but_insufficient

end VulnologyTests.Proofs.RestrictedPathMediation
