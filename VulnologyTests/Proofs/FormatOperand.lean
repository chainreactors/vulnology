import Vulnology.CWE.FormatOperand

namespace VulnologyTests.Proofs.FormatOperand

theorem case_134_no_observed_invocation : (
open CWE CWE.FormatOperand in ∀ {Q F A E R S : Type} {m : FormatOperand Q F A E R S} {q}, (∀ f args env result, ¬ m.use.invokes q f args env result) → ¬ UseOfExternallyControlledFormatString m q
) :=
@CWE.FormatOperand.no_invocation

theorem case_134_only_internal_formats : (
open CWE CWE.FormatOperand in ∀ {Q F A E R S : Type} {m : FormatOperand Q F A E R S} {q}, (∀ b, m.used q b → ¬ m.external q b.source) → ¬ UseOfExternallyControlledFormatString m q
) :=
@CWE.FormatOperand.internal_formats

end VulnologyTests.Proofs.FormatOperand
