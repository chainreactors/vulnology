import Vulnology.CWE.GeneratedLabels

namespace VulnologyTests.Proofs.GeneratedLabels

theorem case_1101_eager_import_exactly_when_used : (
open CWE.GeneratedLabels CWE in ∀ (e : Emit) (used : Bool), RelianceOnRuntimeComponentInGeneratedCode (e.model used) () () ↔ used = true ∧ e = .helper
) :=
CWE.GeneratedLabels.dependency_iff

end VulnologyTests.Proofs.GeneratedLabels
