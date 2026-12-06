import Vulnology.CWE.SubscriptionActions
import Vulnology.Theories.TransitionSystem

namespace CWE.Subscription.Histories

abbrev Advances (r : Report) (before : Board) (s : Step) (after : Board) : Prop :=
  transition r before s = .ok after

theorem checked_run {r : Report} {clock initial steps final}
    (checked : checkHistory r clock initial steps = .ok final) :
    TransitionSystem.Runs (Advances r) initial steps final := by
  induction steps generalizing clock initial with
  | nil =>
    have eq : initial = final := Except.ok.inj checked
    subst final
    exact .nil _
  | cons s rest ih =>
    unfold checkHistory at checked
    split at checked
    · contradiction
    · cases result : transition r initial s with
      | error reason => simp [result, Except.bind] at checked
      | ok next => exact .cons result (ih (by simpa [result, Except.bind] using checked))

private theorem observed {r before s after} (step : Advances r before s after) :
    ∃ row, before[s.actor]? = some row ∧ s.accepted = r.permits row ∧
      after = (if s.accepted then before.set s.actor (r.operation.choices row s.choice) else before) := by
  unfold Advances transition at step
  split at step
  · contradiction
  next row found =>
    split at step
    · contradiction
    next =>
      split at step
      · contradiction
      next allowed =>
        let next := if s.accepted then before.set s.actor (r.operation.choices row s.choice) else before
        change (if next = s.board then .ok next else .error Error.differentBoard) = Except.ok after at step
        by_cases same : next = s.board
        · exact ⟨row, found, by simpa using allowed, (Except.ok.inj (by simpa only [if_pos same] using step)).symm⟩
        · simp [same] at step

def AtMostOneChoice (board : Board) := ∀ row ∈ board, row.length ≤ 1

theorem unique_histories {r : Report} (protects : r.guarded = true ∨ r.operation = .replace) {steps final}
    (checked : checkHistory r 0 (List.replicate r.members []) steps = .ok final) : AtMostOneChoice final := by
  apply TransitionSystem.invariant (safe := AtMostOneChoice) _ _ (checked_run checked)
  · intro before s after step safe row member
    obtain ⟨old, _, allowed, update⟩ := observed step
    rw [update] at member
    split at member
    next admitted =>
      rcases List.mem_or_eq_of_mem_set member with existing | rfl
      · exact safe row existing
      · rcases protects with guarded | replaces
        · have empty : old = [] := by simpa [Report.permits, guarded] using allowed.symm.trans admitted
          subst old
          cases op : r.operation <;> simp [Update.choices]
        · simp [replaces, Update.choices]
    · exact safe row member
  · intro row member
    rw [List.eq_of_mem_replicate member]
    decide

private def remaining (board : Board) (actor : Nat) : Nat := if board[actor]? = some [] then 1 else 0

private theorem guarded_step {r : Report} (guarded : r.guarded = true) {before s after}
    (step : Advances r before s after) (actor : Nat) :
    (if s.actor == actor && s.accepted then 1 else 0) + remaining after actor ≤ remaining before actor := by
  obtain ⟨row, found, allowed, update⟩ := observed step
  rw [update]
  cases accepted : s.accepted with
  | false => simp [accepted]
  | true =>
    have empty : row = [] := by simpa [Report.permits, guarded, accepted] using allowed.symm
    subst row
    obtain ⟨bound, _⟩ := List.getElem?_eq_some_iff.mp found
    by_cases same : s.actor = actor
    · subst actor
      cases op : r.operation <;> simp [accepted, remaining, found, bound, op, Update.choices]
    · simp [accepted, remaining, same]

private theorem remaining_bounds_history {r : Report} (guarded : r.guarded = true) {initial steps final}
    (run : TransitionSystem.Runs (Advances r) initial steps final) (actor : Nat) :
    steps.countP (fun s => s.actor == actor && s.accepted) ≤ remaining initial actor := by
  induction run with
  | nil => simp
  | cons step rest ih =>
    have used := guarded_step guarded step actor
    simp only [List.countP_cons]
    omega

theorem guarded_histories {r : Report} (guarded : r.guarded = true) {clock initial steps final}
    (checked : checkHistory r clock initial steps = .ok final) (actor : Nat) :
    steps.countP (fun s => s.actor == actor && s.accepted) ≤ 1 := by
  exact Nat.le_trans (remaining_bounds_history guarded (checked_run checked) actor)
    (by unfold remaining; split <;> decide)

/-- The claim ranges over arbitrary finite histories of the admitted operation,
including histories longer than the native fixture budget. -/
def AllActionHistories (r : Report) (p : Actions.Requirement) : Prop :=
  ∀ (steps : List Step) final actor row, checkHistory r 0 (List.replicate r.members []) steps = .ok final →
    final[actor]? = some row → ¬ ImproperEnforcementOfSingleUniqueAction
      (Actions.model ⟨actor, steps, row⟩ p) actor ()

theorem enforces_all_histories {r : Report} {p : Actions.Requirement}
    (once : p.once = true → r.guarded = true)
    (unique : p.unique = true → r.guarded = true ∨ r.operation = .replace) : AllActionHistories r p := by
  intro steps final actor row checked found
  apply enforced_action_limits_exclude_single_action_error
  · intro required i j hi hj
    have bound := guarded_histories (once required) checked actor
    change i < steps.countP (fun s => s.actor == actor && s.accepted) at hi
    change j < steps.countP (fun s => s.actor == actor && s.accepted) at hj
    omega
  · intro required x y hx hy
    have bound := unique_histories (unique required) checked row (List.mem_of_getElem? found)
    have mx := hx.2
    have my := hy.2
    change x ∈ row at mx
    change y ∈ row at my
    cases row with
    | nil => simp at mx
    | cons first tail =>
      cases tail with
      | nil => simp_all
      | cons second rest => simp at bound

theorem observed_violation_refutes_all {r : Report} {p : Actions.Requirement} {steps final actor row}
    (checked : checkHistory r 0 (List.replicate r.members []) steps = .ok final)
    (found : final[actor]? = some row) (bad : Actions.violated p ⟨actor, steps, row⟩ = true) :
    ¬ AllActionHistories r p :=
  fun safe => safe steps final actor row checked found ((Actions.correct ..).mp bad)

end CWE.Subscription.Histories
