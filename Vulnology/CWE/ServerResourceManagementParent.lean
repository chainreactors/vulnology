import Vulnology.CWE.CWE1065ServerResourceManagement
import Vulnology.CWE.CWE695LowLevelFunctionality

namespace CWE.ServerResources

/-- Both classifications concern the same call. To derive CWE-695 the
governing framework must explicitly prohibit it at this applicable use. -/
theorem bypass_with_prohibition_implies_695 {C S T V O : Type} [DecidableEq C] [DecidableEq T]
    (m : ServerResources C S T V O) (spec : CodeUseSpecification.Model C S T)
    (bound : ∀ entry ∈ m.lowLevelCalls, entry.1 ∈ spec.uses)
    (rule : ∀ entry ∈ m.lowLevelCalls, m.bypassesAPI entry.1 entry.2 →
      spec.required entry.1 ∧ spec.policy.decision entry.1 = .ok .prohibited)
    (wrong : RuntimeResourceManagementInServerComponent m) :
    UseOfLowLevelFunctionality spec (fun use => ∃ op, (use, op) ∈ m.lowLevelCalls) := by
  obtain ⟨⟨use, op⟩, actual, bypass⟩ := wrong
  obtain ⟨required, prohibited⟩ := rule _ actual bypass
  exact ⟨use, bound _ actual, required, ⟨op, actual⟩, prohibited⟩

theorem permitted_bypass_without_695 :
    ∃ (m : ServerResources Unit Nat Bool Unit Unit) (spec : CodeUseSpecification.Model Unit Nat Bool),
      spec.uses = m.lowLevelCalls.map Prod.fst ∧ RuntimeResourceManagementInServerComponent m ∧
      ¬ UseOfLowLevelFunctionality spec (fun use => ∃ op, (use, op) ∈ m.lowLevelCalls) := by
  let use : ProhibitedCode.Use Unit Nat Bool := ⟨(), 3, false⟩
  let m : ServerResources Unit Nat Bool Unit Unit :=
    ⟨[(use, ())], fun _ _ => True, fun _ _ _ endpoint => endpoint = true⟩
  let spec : CodeUseSpecification.Model Unit Nat Bool :=
    ⟨⟨(), [(false, .permitted)]⟩, [use], ⟨.framework, "pool", "1"⟩, fun _ => True⟩
  refine ⟨m, spec, rfl, ⟨(use, ()), List.mem_singleton_self _, (), trivial, ⟨true, rfl⟩, by decide⟩, ?_⟩
  rintro ⟨u, member, _, _, prohibited⟩
  have eq : u = use := List.mem_singleton.mp member
  subst u
  have allowed : spec.policy.decision use = .ok .permitted := rfl
  rw [allowed] at prohibited
  cases prohibited

end CWE.ServerResources
