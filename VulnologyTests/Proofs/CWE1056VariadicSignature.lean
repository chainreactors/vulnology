import Vulnology.CWE.CWE1056VariadicSignature

namespace VulnologyTests.Proofs.CWE1056VariadicSignature

theorem case_1056_fixed_slots_are_bounded : (
¬ CWE.InvokableControlElementWithVariadicParameters (.bounded 5)
) :=
by decide

theorem case_1056_rest_only_is_variadic : (
CWE.InvokableControlElementWithVariadicParameters (.variadic 0 .unbounded)
) :=
by decide

theorem case_1056_fixed_prefix_does_not_remove_rest : (
CWE.InvokableControlElementWithVariadicParameters (.variadic 5 .unbounded)
) :=
by decide

theorem case_1056_bounded_tail_can_vary : (
CWE.InvokableControlElementWithVariadicParameters (.variadic 1 (.bounded 2 0))
) :=
by decide

end VulnologyTests.Proofs.CWE1056VariadicSignature
