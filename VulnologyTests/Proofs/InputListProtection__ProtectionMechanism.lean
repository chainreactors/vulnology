import Vulnology.Mod.InputListProtection
import Vulnology.CWE.ProtectionMechanism

namespace VulnologyTests.Proofs.InputListProtection__ProtectionMechanism

theorem case_184_to_693_unsafe_input_passes_all_applied_controls : (
open CWE in ∀ {I K T C : Type} (p : InputListProtection I K) (defense : Protection I T C) input threat,
  defense.required input threat → p.validation.site.check input = some true →
  (∀ control, defense.definedFor control threat → defense.applied control input → defense.sufficient control input threat →
    p.validation.site.check input = some true → p.validation.property input) →
  IncompleteDenylist p input → ProtectionMechanismFailure defense input threat
) :=
fun p defense input threat required accepted protects bad =>
  CWE.Protection.failure_of_unmet_requirement required
    (fun c designated applied sufficient => protects c designated applied sufficient accepted) bad.2.2.2

theorem case_184_secondary_guard_rejects_omitted_unsafe_input : (
open CWE CWE.ListProtectionExamples in
  let guard := Protection.single (fun _ : Nat => True) (fun i => (guardedDeny.validation.site.check i).isSome = true)
    (fun i => guardedDeny.validation.Correct i)
  IncompleteDenylist guardedDeny 10 ∧ ¬ ProtectionMechanismFailure guard 10 ()
) :=
open CWE CWE.ListProtectionExamples in by
  refine ⟨independent_guard_compensates_for_denylist.1, Protection.effective (c := ()) trivial rfl ?_⟩
  exact Decision.correct_decide (10 % 10 ≠ 0)

end VulnologyTests.Proofs.InputListProtection__ProtectionMechanism
