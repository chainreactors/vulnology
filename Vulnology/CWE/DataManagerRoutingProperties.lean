import Vulnology.CWE.DataManagerRouting

namespace CWE.DataManagerRouting

/-- Every consistent completion may retain the observed uses and can add
others. Here two explicit completions exhibit the ambiguity of a missing fact. -/
private def completion {Site Component : Type} (e : Evidence Site Component) (central useExpected : Bool) :
    Deployment Component where
  dedicatedCentral := fun _ => central = true
  uses := fun c => c ∈ e.used ∨ (c = e.routes.expected ∧ useExpected = true)

private theorem compatible_completion {Site Component : Type} (e : Evidence Site Component) (central used : Bool)
    (designation : ∀ b ∈ e.dedicated, central = b) : e.Compatible (completion e central used) := by
  exact ⟨fun b present => by simp [completion, designation b present], fun _ found => Or.inl found⟩

theorem Evidence.compatible_exists {Site Component : Type} (e : Evidence Site Component) :
    ∃ d, e.Compatible d := by
  cases h : e.dedicated with
  | none => exact ⟨_, compatible_completion e false false (by simp [h])⟩
  | some b => exact ⟨_, compatible_completion e b false (by simp [h])⟩

/-- An unresolved deployment check admits two deployments agreeing with all
the evidence, one exhibiting the weakness and one excluding it. -/
theorem Evidence.unresolved_has_both {Site Component : Type} [DecidableEq Component]
    {e : Evidence Site Component} {rule : Rule} {reason : Error} (unresolved : e.assess rule = .error reason) :
    (∃ d, e.Compatible d ∧ rule.meaning e.routes d) ∧
      ∃ d, e.Compatible d ∧ ¬ rule.meaning e.routes d := by
  by_cases bypass : DataAccessOutsideExpectedManager e.routes
  · cases rule with
    | expectedManager => simp [Evidence.assess, bypass] at unresolved
    | dedicatedCentral =>
      have yes (agree : ∀ b ∈ e.dedicated, true = b) :
          ∃ d, e.Compatible d ∧ DataAccessOutsideDedicatedCentralManager e.routes d :=
        ⟨_, compatible_completion e true true agree, rfl, Or.inr ⟨rfl, rfl⟩, bypass⟩
      cases role : e.dedicated with
      | none =>
        exact ⟨yes (by simp [role]), _, compatible_completion e false true (by simp [role]),
          fun h => Bool.noConfusion h.1⟩
      | some b =>
        cases b with
        | false => simp [Evidence.assess, bypass, role] at unresolved
        | true =>
          by_cases observed : e.routes.expected ∈ e.used
          · simp [Evidence.assess, bypass, role, observed] at unresolved
          · refine ⟨yes (by simp [role]), _, compatible_completion e true false (by simp [role]), ?_⟩
            intro h
            simpa [completion, observed] using h.2.1
  · simp [Evidence.assess, bypass] at unresolved

/-- Completeness on partial evidence: an answer is available exactly when
every compatible deployment gives that answer for the selected CWE. -/
theorem Evidence.decision_iff_agreement {Site Component : Type} [DecidableEq Component]
    (e : Evidence Site Component) (rule : Rule) (b : Bool) :
    e.assess rule = .ok b ↔ ∀ d, e.Compatible d → (b = true ↔ rule.meaning e.routes d) := by
  constructor
  · exact fun result d compatible => e.assessed_iff d compatible result
  · intro agreed
    cases h : e.assess rule with
    | error reason =>
      obtain ⟨⟨yes, yesCompatible, present⟩, ⟨no, noCompatible, absent⟩⟩ := e.unresolved_has_both h
      exact (absent ((agreed no noCompatible).mp ((agreed yes yesCompatible).mpr present))).elim
    | ok v =>
      obtain ⟨d, compatible⟩ := e.compatible_exists
      have same := (e.assessed_iff d compatible h).trans (agreed d compatible).symm
      cases v <;> cases b <;> simp_all

end CWE.DataManagerRouting
