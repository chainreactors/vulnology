import Vulnology.CWE.RandomScheme
import Vulnology.CWE.ProtectionMechanism

namespace VulnologyTests.Proofs.RandomScheme__ProtectionMechanism

theorem case_330_to_693_actual_random_law_below_required_quality : (
open CWE in ∀ {S L T C : Type} (scheme : RandomScheme S L) (use : RandomUse S L) (defense : Protection S T C) s threat,
  defense.required s threat →
  (∀ c, defense.definedFor c threat → defense.applied c s → defense.sufficient c s threat →
    ∀ law, use.relies s → scheme.applied s law → use.consumes s law → use.adequate s law) →
  UseOfInsufficientlyRandomValues scheme s use → ProtectionMechanismFailure defense s threat
) :=
fun m use defense s threat required enforces ⟨law, applied, relies, consumes, inadequate⟩ =>
  CWE.Protection.failure_of_unmet_requirement required
    (fun c declared live adequate => enforces c declared live adequate law relies applied consumes) inadequate

theorem case_330_random_law_insufficient_for_one_use_can_satisfy_another : (
open CWE in
  let scheme := RandomScheme.observed 2
  let use : RandomUse Unit Nat := ⟨fun _ => True, fun _ law => law = 2, fun _ law => 4 ≤ law⟩
  let defense : Protection Unit Nat Nat :=
    ⟨fun _ _ => True, fun law _ => scheme.applied () law, fun law _ => use.consumes () law, fun law _ minimum => minimum ≤ law⟩
  UseOfInsufficientlyRandomValues scheme () use ∧ ProtectionMechanismFailure defense () 4 ∧ ¬ ProtectionMechanismFailure defense () 2
) :=
open CWE in by
  refine ⟨⟨2, rfl, trivial, rfl, by decide⟩, ⟨trivial, ?_⟩, Protection.effective (c := 2) rfl rfl (by decide)⟩
  rintro ⟨law, actual, _, adequate⟩
  have same : law = 2 := actual
  rw [same] at adequate
  exact (by decide : ¬ 4 ≤ 2) adequate

end VulnologyTests.Proofs.RandomScheme__ProtectionMechanism
