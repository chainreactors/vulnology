import Vulnology.CWE.StagedAccessReplay

namespace VulnologyTests.Proofs.StagedAccessReplay

theorem case_654_replayed_gate_unique : (
open CWE.StagedAccessDecision CWE.StagedAccessReplay in
∀ {read : Bool → Option Bool → Except Error Bool} {required : Bool → Bool} {first second : Gate}, observes read required first → observes read required second → first = second
) :=
@CWE.StagedAccessReplay.observed_gate_unique

end VulnologyTests.Proofs.StagedAccessReplay
