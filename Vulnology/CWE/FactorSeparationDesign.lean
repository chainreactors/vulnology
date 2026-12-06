import Vulnology.CWE.StagedAccessDecision
import Vulnology.CWE.SecureDesignPrinciples

namespace CWE.StagedAccessDecision.Separation

open AuthenticationMethodUse (Role)
open SecureDesign Conventions

/-- The design requires two independent successful verifiers in selected
operation modes. Inspect every Boolean input with at least one failed gate. -/
def grantsWithoutPair (run : Gate) (mode : Bool) : Bool :=
  run mode (answers false false) || run mode (answers true false) || run mode (answers false true)

def principle (requiresPair : Bool → Bool) : Rule Gate Bool Empty :=
  reportedRule "separation-of-privilege" .general fun run =>
    [false, true].filter (fun mode => requiresPair mode && grantsWithoutPair run mode)

theorem review_iff (requiresPair : Bool → Bool) (run : Gate) :
    underPrinciple (principle requiresPair) run ↔ ∃ mode, requiresPair mode = true ∧ grantsWithoutPair run mode = true := by
  rw [principle, reported_iff]
  constructor
  · intro nonempty
    obtain ⟨mode, present⟩ := List.exists_mem_of_ne_nil _ nonempty
    exact ⟨mode, by simpa using (List.mem_filter.mp present).2⟩
  · rintro ⟨mode, required, grants⟩
    have present : mode ∈ [false, true] := by cases mode <;> decide
    exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨present, by simp [required, grants]⟩)

private theorem determines_can_grant_without_pair {run w c field result}
    (h : (review run w).determines () c field result) : grantsWithoutPair run c = true := by
  obtain ⟨g, _, _, _, _, grant, _⟩ := h.2.1
  have accepts : result (g field) = true := Option.some.inj ((h.2.2 g trivial).symm.trans grant)
  let alone := match field with
    | .primary => answers (g .primary) false
    | .additional => answers false (g .additional)
  have retains : alone field = g field := by cases field <;> rfl
  have grantAlone : run c alone = true := (Option.some.inj (h.2.2 alone trivial)).trans (retains ▸ accepts)
  cases field with
  | primary => cases v : g .primary <;> simp_all [alone, grantsWithoutPair]
  | additional => cases v : g .additional <;> simp_all [alone, grantsWithoutPair]

theorem single_factor_violates_pair_requirement {run w}
    (wrong : RelianceOnSingleFactorInSecurityDecision (review run w) () ()) :
    underPrinciple (principle (fun _ => true)) run := by
  obtain ⟨_, field, _, _, relies⟩ := wrong
  obtain ⟨mode, result, determines⟩ := AccessDecision.determining_case relies
  exact (review_iff _ _).mpr ⟨mode, rfl, determines_can_grant_without_pair determines⟩

theorem step_up_only_requirement {w : Workload} (regular : w.weight true < w.weight false) :
    RelianceOnSingleFactorInSecurityDecision (review stepUp w) () () ∧
      ¬ underPrinciple (principle id) stepUp := by
  refine ⟨(predominant_iff _).mpr regular, ?_⟩
  rw [review_iff]
  rintro ⟨mode, required, grant⟩
  change mode = true at required
  subst mode
  exact Bool.noConfusion grant

end CWE.StagedAccessDecision.Separation
