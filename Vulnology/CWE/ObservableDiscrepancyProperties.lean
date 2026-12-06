import Vulnology.CWE.ObservableDiscrepancyCore
import Vulnology.CWE.ControlAuditRuntime
import Vulnology.Theories.CheckedInput
import Vulnology.CWE.ObservableDiscrepancyInterpretation

namespace CWE.ObservableDiscrepancyRuntime

theorem advance_is_one_tick (event trace) :
    (advance event trace).tick = trace.tick + 1 ∧
    (advance event trace).events = trace.events ++ [event] := ⟨rfl, rfl⟩

theorem run_clock_counts_executed_instructions (ready : ReadyWorld) :
    (run ready).tick = (run ready).events.length := by
  dsimp only [run, advance, initial]
  repeat' first | (split <;> simp_all) | (simp_all; done)

theorem run_returns_actual_comparison (ready : ReadyWorld) :
    (run ready).result = (ready.storedPassword.isSome && (some ready.world.input.password == ready.storedPassword)) := by
  cases stored : ready.storedPassword <;> simp [run, stored, advance]

theorem all_programs_have_equivalent_functionality (left right : Program) (world : World) :
    (run ⟨world, left⟩).result = (run ⟨world, right⟩).result := by
  rw [run_returns_actual_comparison, run_returns_actual_comparison]
  rfl

theorem components_really_combine_to_result (ready : ReadyWorld) :
    combine (run ready).components = (run ready).result := by
  dsimp only [run, advance, initial]
  repeat' first | (split <;> simp_all [combine, Trace.components]) | (simp_all [combine, Trace.components]; done)
  all_goals cases presence : ready.storedPassword.isSome <;> simp_all

theorem evaluate_done {catalog request prepared completed}
    (actual : evaluate catalog request = .done prepared completed) :
    prepare catalog request = .ok prepared ∧ completed = ⟨run prepared.left, run prepared.right⟩ := by
  unfold evaluate at actual
  split at actual
  · contradiction
  · cases actual
    exact ⟨by assumption, rfl⟩

theorem preparation_completes_before_all_effects {catalog request prepared}
    (actual : prepare catalog request = .ok prepared) :
    evaluate catalog request = .done prepared ⟨run prepared.left, run prepared.right⟩ := by
  simp [evaluate, actual]

theorem different_views_decode_the_two_facts (first second : Observation) (leftFact rightFact : Information)
    (different : first ≠ second) :
    decode first second leftFact rightFact first = some leftFact ∧
    decode first second leftFact rightFact second = some rightFact := by
  simp [decode, different, Ne.symm different]

theorem equal_views_decode_no_fact (observation : Observation) (leftFact rightFact : Information) :
    ∀ observed, decode observation observation leftFact rightFact observed = none := by
  intro observed
  simp [decode]

theorem actual_difference_forms_pair {catalog request prepared completed}
    (actual : evaluate catalog request = .done prepared completed) (channel : Channel)
    (required : prepared.policy.requiresSame = true) (accessible : allowed prepared.policy channel = true)
    (publicSame : publicView prepared completed .primary = publicView prepared completed .alternate)
    (approvedContrast : contrast prepared.focus prepared.left prepared.right)
    (factsDiffer : fact prepared.focus prepared.left ≠ fact prepared.focus prepared.right)
    (observationsDiffer : view channel completed.left ≠ view channel completed.right) :
    (model catalog request prepared completed actual channel).Pair prepared.actor .primary .alternate := by
  refine ⟨trivial, trivial, ⟨rfl, required, publicSame, approvedContrast⟩, factsDiffer,
    view channel completed.left, view channel completed.right, ?_, ?_, rfl, rfl, ?_, ?_, observationsDiffer⟩
  · simp [model, observe, accessible, Completed.trace]
  · simp [model, observe, accessible, Completed.trace]
  · exact (different_views_decode_the_two_facts _ _ _ _ observationsDiffer).1
  · exact (different_views_decode_the_two_facts _ _ _ _ observationsDiffer).2

theorem lookupUnique_preserves_approved_values [BEq Key]
    {entries : List (Key × Value)} {key : Key} {value approved : Value}
    (all : ∀ entry ∈ entries, entry.2 = approved)
    (actual : lookupUnique missing ambiguous key entries = .ok value) : value = approved :=
  CheckedInput.lookupUnique_preserves_values all actual

theorem resolve_preserves_approved_program {catalog world ready approved}
    (all : ∀ entry ∈ catalog, entry.2 = approved)
    (actual : resolve catalog world = .ok ready) : ready.program = approved := by
  simp only [resolve, bind, Except.bind, pure, Except.pure] at actual
  split at actual
  · contradiction
  · rename_i program found
    split at actual
    · contradiction
    · cases actual
      exact lookupUnique_preserves_approved_values all found

theorem prepare_resolves_both_worlds {catalog request prepared}
    (actual : prepare catalog request = .ok prepared) :
    ∃ left right, resolve catalog left = .ok prepared.left ∧ resolve catalog right = .ok prepared.right := by
  simp only [prepare, bind, Except.bind, pure, Except.pure] at actual
  repeat' first | split at actual | contradiction
  all_goals cases actual <;> exact ⟨_, _, by assumption, by assumption⟩

theorem repaired_preparation_selects_only_repaired_programs {request prepared}
    (actual : prepare repairedCatalog request = .ok prepared) :
    prepared.left.program = repaired ∧ prepared.right.program = repaired := by
  obtain ⟨left, right, leftActual, rightActual⟩ := prepare_resolves_both_worlds actual
  have all : ∀ entry ∈ repairedCatalog, entry.2 = repaired := by
    intro entry present
    simp [repairedCatalog] at present
    rcases present with rfl | rfl <;> rfl
  exact ⟨resolve_preserves_approved_program all leftActual, resolve_preserves_approved_program all rightActual⟩

def uniformView (channel : Channel) (result : Bool) : Observation :=
  match channel with
  | .response => .response [if result then [12] else [9]]
  | .behavior => .behavior [.close]
  | .internal => .internal [.lookup, .compare]
  | .timing => .timing 4

theorem repaired_view_depends_only_on_public_result (ready : ReadyWorld) (channel : Channel)
    (program : ready.program = repaired) :
    view channel (run ready) = uniformView channel (run ready).result := by
  cases channel <;> simp [view, run, program, repaired, uniformView, Trace.responses,
    Trace.behavior, Trace.components, advance, initial]

theorem repaired_execution_has_no_pair {request prepared completed}
    (actual : evaluate repairedCatalog request = .done prepared completed) :
    ∀ channel actor left right, ¬ (model repairedCatalog request prepared completed actual channel).Pair actor left right := by
  intro channel actor left right pair
  have selected := repaired_preparation_selects_only_repaired_programs (evaluate_done actual).1
  have completedActual := (evaluate_done actual).2
  have everyView (side : Side) :
      view channel (completed.trace side) = uniformView channel (completed.trace side).result := by
    rw [completedActual]
    cases side
    · exact repaired_view_depends_only_on_public_result _ _ selected.1
    · exact repaired_view_depends_only_on_public_result _ _ selected.2
  have publicSame : publicView prepared completed left = publicView prepared completed right := pair.2.2.1.2.2.1
  have resultSame : (completed.trace left).result = (completed.trace right).result :=
    congrArg (fun value : Input × Bool × Option Nat => value.2.1) publicSame
  have observedSame : observe prepared completed channel actor left = observe prepared completed channel actor right := by
    simp only [observe]
    rw [everyView left, everyView right, resultSame]
  rcases pair with ⟨_, _, _, _, first, second, firstActual, secondActual, _, _, _, _, different⟩
  change observe prepared completed channel actor left = some first at firstActual
  change observe prepared completed channel actor right = some second at secondActual
  rw [firstActual, secondActual] at observedSame
  exact different (Option.some.inj observedSame)


theorem known_authorization_excludes_203 {catalog request prepared completed}
    (actual : evaluate catalog request = .done prepared completed) (channel : Channel)
    (leftAllowed : prepared.leftAuthorization = true) (rightAllowed : prepared.rightAuthorization = true) :
    ¬ ObservableDiscrepancy (model catalog request prepared completed actual channel) := by
  rintro ⟨actor, left, right, pair, unauthorized⟩
  have sameActor : actor = prepared.actor := pair.2.2.1.1
  subst actor
  cases left <;> cases right <;>
    simp [ObservableDifference.Unauthorized, model, Prepared.world, leftAllowed, rightAllowed] at unauthorized

theorem unavailable_channel_has_no_pair {catalog request prepared completed}
    (actual : evaluate catalog request = .done prepared completed) (channel : Channel)
    (unavailable : allowed prepared.policy channel = false) :
    ∀ actor left right, ¬ (model catalog request prepared completed actual channel).Pair actor left right := by
  rintro actor left right ⟨_, _, _, _, first, _, firstActual, _⟩
  simp [model, observe, unavailable] at firstActual


theorem publicly_distinct_conditions_have_no_pair {catalog request prepared completed}
    (actual : evaluate catalog request = .done prepared completed) (channel : Channel)
    (different : publicView prepared completed .primary ≠ publicView prepared completed .alternate) :
    ∀ actor left right, ¬ (model catalog request prepared completed actual channel).Pair actor left right := by
  intro actor left right pair
  cases left <;> cases right
  · exact pair.2.2.2.1 rfl
  · exact different pair.2.2.1.2.2.1
  · exact different pair.2.2.1.2.2.1.symm
  · exact pair.2.2.2.1 rfl

theorem identical_facts_have_no_pair {catalog request prepared completed}
    (actual : evaluate catalog request = .done prepared completed) (channel : Channel)
    (same : fact prepared.focus prepared.left = fact prepared.focus prepared.right) :
    ∀ actor left right, ¬ (model catalog request prepared completed actual channel).Pair actor left right := by
  intro actor left right pair
  have different := pair.2.2.2.1
  cases left <;> cases right <;> simp [model, Prepared.world, same] at different


theorem response_discrepancy_requires_outside_sphere {catalog request prepared completed}
    (actual : evaluate catalog request = .done prepared completed)
    (h : ObservableResponseDiscrepancy (responseModel catalog request prepared completed actual)) :
    prepared.policy.outsideSphere = true := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, outside, _⟩
  exact outside.2

theorem product_discrepancy_requires_hidden_identity {catalog request prepared completed}
    (actual : evaluate catalog request = .done prepared completed)
    (h : ObservableEquivalentProductDiscrepancy (productModel catalog request prepared completed actual)) :
    prepared.policy.hideIdentity = true := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, hidden, _⟩
  exact hidden.2

theorem timing_discrepancy_requires_security_relevance {catalog request prepared completed}
    (actual : evaluate catalog request = .done prepared completed)
    (h : ObservableTimingDiscrepancy (timingModel catalog request prepared completed actual)) :
    prepared.policy.securityRelevant = true := by
  rcases h with ⟨_, _, _, _, _, _, relevant, _⟩
  exact relevant.1


theorem every_result_is_audited (operation request history) :
    execute operation request history =
      (operation request, history ++ [⟨request.occurrence, summarize (operation request)⟩]) := rfl

end CWE.ObservableDiscrepancyRuntime
