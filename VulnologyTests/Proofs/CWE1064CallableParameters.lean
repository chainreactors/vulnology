import Vulnology.CWE.CWE1064CallableParameters

namespace VulnologyTests.Proofs.CWE1064CallableParameters

theorem case_1064_exceeds_approved_maximum : (
CWE.InvokableControlElementWithExcessiveParameters 4 3
) :=
by decide

theorem case_1064_at_approved_maximum : (
¬ CWE.InvokableControlElementWithExcessiveParameters 4 4
) :=
by decide

theorem case_1064_zero_slots_is_valid_under_zero_limit : (
¬ CWE.InvokableControlElementWithExcessiveParameters 0 0
) :=
by decide

end VulnologyTests.Proofs.CWE1064CallableParameters
