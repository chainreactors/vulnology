import Vulnology.CWE.FormatOperandValidation

namespace VulnologyTests.Proofs.FormatOperandValidation

theorem case_134_to_20 : (
open CWE CWE.FormatOperand in ∀ {Q F A E R S : Type} {m : FormatOperand Q F A E R S} {q} {required property : Binding F A S → Prop} {check : Binding F A S → Option Bool}, UseOfExternallyControlledFormatString m q → (∀ b, m.used q b → m.external q b.source → required b) → (∀ b, m.used q b → m.external q b.source → check b = none ∨ ∃ decision, check b = some decision ∧ ¬ Decision.Agrees (property b) decision) → ∃ b, ImproperInputValidation (m.validation q required property check) b
) :=
@CWE.FormatOperand.to_validation

end VulnologyTests.Proofs.FormatOperandValidation
