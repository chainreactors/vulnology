import Vulnology.CWE.FormatOperand
import Vulnology.CWE.InputValidationProperties

namespace CWE.FormatOperand

variable {Q F A E R S : Type}

/-- Fix the occurrence, then validate the same operand binding and source
under an independently supplied obligation, property and observed decision. -/
def validation (m : FormatOperand Q F A E R S) (q : Q) (required property : Binding F A S → Prop)
    (check : Binding F A S → Option Bool) : InputValidation (Binding F A S) where
  site := {
    inScope _ := m.use.inScope q
    received b := m.used q b ∧ m.external q b.source
    mustValidate := required
    check := check }
  property := property

theorem to_validation {m : FormatOperand Q F A E R S} {q} {required property : Binding F A S → Prop}
    {check : Binding F A S → Option Bool} (bad : UseOfExternallyControlledFormatString m q)
    (duty : ∀ b, m.used q b → m.external q b.source → required b)
    (gap : ∀ b, m.used q b → m.external q b.source →
      check b = none ∨ ∃ decision, check b = some decision ∧ ¬ Decision.Agrees (property b) decision) :
    ∃ b, ImproperInputValidation (m.validation q required property check) b := by
  obtain ⟨b,used,external⟩ := bad
  exact ⟨b,inputValidation_iff_missing_or_wrong.mpr
    ⟨⟨used.1,⟨used,external⟩,duty b used external⟩,gap b used external⟩⟩

theorem no_required_validation (m : FormatOperand Q F A E R S) (q : Q)
    (property : Binding F A S → Prop) (check : Binding F A S → Option Bool) :
    ¬ ∃ b, ImproperInputValidation (m.validation q (fun _ => False) property check) b :=
  fun ⟨_, h⟩ => h.1.2.2

end CWE.FormatOperand
