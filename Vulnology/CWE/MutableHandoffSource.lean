import Vulnology.CWE.MutableHandoffDelivery
import Vulnology.Theories.CheckedAssessment

namespace CWE.MutableHandoff.Source

structure Evidence where
  delivery : Delivery Recipient Nat
  approved : Recipient
  untrusted : Bool

def Evidence.criterion (e : Evidence) (a : Recipient) : Prop := a = e.approved ∧ e.untrusted = true

private def Evidence.answer (q : Channel) (e : Evidence) : Bool :=
  e.delivery.channel == q && e.delivery.recipient == some e.approved && e.untrusted &&
    e.delivery.original.any e.delivery.writable.contains

private theorem correct (q : Channel) (e : Evidence) :
    e.answer q = true ↔ Violates q e.delivery e.criterion := by
  simp [Evidence.answer, Violates, Evidence.criterion, Delivery.Shared, and_assoc, List.any_eq_true]
  intro _
  constructor
  · rintro ⟨actual, trust, shared⟩
    exact ⟨e.approved, actual, rfl, trust, shared⟩
  · rintro ⟨a, actual, rfl, trust, shared⟩
    exact ⟨actual, trust, shared⟩

def inspect (q : Channel) (r : Report) (source sr rr : String) (approval : Option Approval) :
    Except Error Evidence := do
  let (d,a) ← inspectDelivery q r source sr rr approval
  let trust ← CheckedInput.require .unknownTrust a.untrusted
  return ⟨d, a.recipient, trust⟩

def assess (q r source sr rr a) := (inspect q r source sr rr a).map (Evidence.answer q)

theorem positive_iff (q r source sr rr a) : assess q r source sr rr a = .ok true ↔
    ∃ e, inspect q r source sr rr a = .ok e ∧ Violates q e.delivery e.criterion :=
  CheckedAssessment.positive_iff _ _ _ (correct q)

theorem negative_iff (q r source sr rr a) : assess q r source sr rr a = .ok false ↔
    ∃ e, inspect q r source sr rr a = .ok e ∧ ¬ Violates q e.delivery e.criterion :=
  CheckedAssessment.negative_iff _ _ _ (correct q)

theorem error_iff (q r source sr rr a reason) : assess q r source sr rr a = .error reason ↔
    inspect q r source sr rr a = .error reason := CheckedAssessment.error_iff _ _ _

end CWE.MutableHandoff.Source
