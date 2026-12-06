import Vulnology.CWE.CWE1056VariadicSignature
import Vulnology.CWE.CWE1120QuantitativeComplexity

namespace VulnologyTests.Proofs.CWE1056VariadicSignature__CWE1120QuantitativeComplexity

theorem case_1056_to_1120_arity_span : (
open CWE in ∀ a : CallableArity, InvokableControlElementWithVariadicParameters a ↔ ExcessiveCodeComplexity (fun x : CallableArity => Except.ok (ε := Empty) x.span) AritySpan.exceeds a 0
) :=
open CWE in by intro a; simpa [ExcessiveCodeComplexity, Except.toOption] using a.variadic_iff_positive_span

theorem case_1056_allowed_single_arity_variation : (
open CWE in let a := CallableArity.variadic 1 (.bounded 2 0); InvokableControlElementWithVariadicParameters a ∧ ¬ ExcessiveCodeComplexity (fun x : CallableArity => Except.ok (ε := Empty) x.span) AritySpan.exceeds a 1
) :=
open CWE in by exact ⟨trivial, by simp [ExcessiveCodeComplexity, Except.toOption, CallableArity.span, AritySpan.exceeds]⟩

end VulnologyTests.Proofs.CWE1056VariadicSignature__CWE1120QuantitativeComplexity
