import Vulnology.CWE.ComponentTrust

namespace VulnologyTests.Proofs.ComponentTrust

theorem case_1357_meets_required_expectations : (
open CWE in ∀ {C E : Type} {m : ComponentTrust C E} {c}, (∀ e, m.expects c e → m.sufficient c e) → ¬ RelianceOnInsufficientlyTrustworthyComponent m c
) :=
@CWE.sufficient_for_expectations_excludes_1357

end VulnologyTests.Proofs.ComponentTrust
