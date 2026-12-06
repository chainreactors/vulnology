import Vulnology.CWE.ProtectionMechanism
import Vulnology.CWE.UserIntervention

namespace CWE.Protection

/-- A sufficient defense for this threat must make this warning noticeable.
An independent confirmation or other compensating control can invalidate this premise. -/
theorem warning_failure (warning : OperationWarning V) {m : Protection P T C} {p : P} {t : T}
    (needed : m.required p t)
    (necessary : m.Covered p t → ∀ v, warning.presented = some v → warning.warrantsAttention v = true)
    (weak : InsufficientUIWarning warning) : ProtectionMechanismFailure m p t := by
  refine ⟨needed, fun defended => ?_⟩
  cases h : warning.presented with
  | none => simp [InsufficientUIWarning, h] at weak
  | some v =>
    have faint : warning.warrantsAttention v = false := by simpa [InsufficientUIWarning, h] using weak.2
    exact Bool.noConfusion (faint.symm.trans (necessary defended v h))

theorem warning_with_effective_alternative :
    ∃ (w : OperationWarning Bool) (m : Protection Unit Unit Bool),
      InsufficientUIWarning w ∧ m.required () () ∧ ¬ ProtectionMechanismFailure m () () := by
  let m : Protection Unit Unit Bool := ⟨fun _ _ => True, fun _ _ => True, fun _ _ => True,
    fun c _ _ => c = true⟩
  exact ⟨⟨true, some false, id⟩, m, by decide, trivial, effective (c := true) trivial trivial rfl⟩

end CWE.Protection
