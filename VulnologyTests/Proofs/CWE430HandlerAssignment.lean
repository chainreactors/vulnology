import Vulnology.CWE.CWE430HandlerAssignment

namespace VulnologyTests.Proofs.CWE430HandlerAssignment

theorem case_430_permitted_bindings : (
open CWE in ∀ {C E H : Type} {m : HandlerAssignment C E H} {c}, (∀ e h, m.boundary.possible c e → m.specified c e → m.available c e = some (some h) → m.permits c e h) → ¬ DeploymentOfWrongHandler m c
) :=
@CWE.permitted_assignments_exclude_wrong_handler

end VulnologyTests.Proofs.CWE430HandlerAssignment
