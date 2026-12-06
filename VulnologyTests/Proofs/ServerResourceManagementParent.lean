import Vulnology.CWE.ServerResourceManagementParent

namespace VulnologyTests.Proofs.ServerResourceManagementParent

theorem case_1065_explicit_prohibition_implies_695 : (
open CWE in ∀ {C S T V O : Type} [DecidableEq C] [DecidableEq T] (m : ServerResources C S T V O) (spec : CodeUseSpecification.Model C S T), (∀ entry ∈ m.lowLevelCalls, entry.1 ∈ spec.uses) → (∀ entry ∈ m.lowLevelCalls, m.bypassesAPI entry.1 entry.2 → spec.required entry.1 ∧ spec.policy.decision entry.1 = .ok .prohibited) → RuntimeResourceManagementInServerComponent m → UseOfLowLevelFunctionality spec (fun use => ∃ op, (use, op) ∈ m.lowLevelCalls)
) :=
@CWE.ServerResources.bypass_with_prohibition_implies_695

theorem case_1065_permitted_bypass_without_695 : (
open CWE in ∃ (m : ServerResources Unit Nat Bool Unit Unit) (spec : CodeUseSpecification.Model Unit Nat Bool), spec.uses = m.lowLevelCalls.map Prod.fst ∧ RuntimeResourceManagementInServerComponent m ∧ ¬ UseOfLowLevelFunctionality spec (fun use => ∃ op, (use, op) ∈ m.lowLevelCalls)
) :=
CWE.ServerResources.permitted_bypass_without_695

end VulnologyTests.Proofs.ServerResourceManagementParent
