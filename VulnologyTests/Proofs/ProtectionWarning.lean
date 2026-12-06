import Vulnology.CWE.ProtectionWarning

namespace VulnologyTests.Proofs.ProtectionWarning

theorem case_357_warning_required_for_defense : (
open CWE in ∀ {P T C V : Type} (w : OperationWarning V) (m : Protection P T C) (p : P) (t : T), m.required p t → (m.Covered p t → ∀ v, w.presented = some v → w.warrantsAttention v = true) → InsufficientUIWarning w → ProtectionMechanismFailure m p t
) :=
by intro P T C V w m p t needed necessary weak; exact CWE.Protection.warning_failure w needed necessary weak

theorem case_357_compensating_control : (
open CWE in ∃ (w : OperationWarning Bool) (m : Protection Unit Unit Bool), InsufficientUIWarning w ∧ m.required () () ∧ ¬ ProtectionMechanismFailure m () ()
) :=
CWE.Protection.warning_with_effective_alternative

end VulnologyTests.Proofs.ProtectionWarning
