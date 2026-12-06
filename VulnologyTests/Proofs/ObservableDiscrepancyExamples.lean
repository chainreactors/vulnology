import VulnologyExamples.ObservableDiscrepancyExamples

namespace VulnologyTests.Proofs.ObservableDiscrepancyExamples

theorem observable_discrepancy_discrepancy_exposes_sensitive_fact : (
open CWE in ∀ {Run Information Actor Observation : Type} {m : ObservableDifference Run Information Actor Observation}
    (discrepancy : ObservableDiscrepancy m)
    (sensitive : ∀ run, m.content.sensitive (m.fact run)),
∃ run, ExposureOfSensitiveInformation m.exposure run
) :=
open CWE in CWE.discrepancy_exposes_sensitive_fact

theorem observable_discrepancy_equal_observations_exclude_discrepancy : (
open CWE in ∀ {Run Information Actor Observation : Type} {m : ObservableDifference Run Information Actor Observation}
    (uniform : ∀ actor left right, m.intendedSame actor left right →
      m.observation actor left = m.observation actor right),
¬ ObservableDiscrepancy m
) :=
open CWE in CWE.equal_observations_exclude_discrepancy

theorem observable_discrepancy_response_discrepancy_is_discrepancy : (
open CWE in ∀ {Run Information Actor Response : Type} {m : ResponseDifference Run Information Actor Response}
    (h : ObservableResponseDiscrepancy m),
ObservableDiscrepancy m.difference
) :=
open CWE in CWE.response_discrepancy_is_discrepancy

theorem observable_discrepancy_behavioral_discrepancy_is_discrepancy : (
open CWE in ∀ {Run Information Actor Behavior : Type} {m : BehavioralDifference Run Information Actor Behavior}
    (h : ObservableBehavioralDiscrepancy m),
ObservableDiscrepancy m.difference
) :=
open CWE in CWE.behavioral_discrepancy_is_discrepancy

theorem observable_discrepancy_internal_discrepancy_is_behavioral : (
open CWE in ∀ {Run Information Actor Behavior Component Result : Type} {m : InternalBehaviorDifference Run Information Actor Behavior Component Result}
    (h : ObservableInternalBehavioralDiscrepancy m),
ObservableBehavioralDiscrepancy m.behavior
) :=
open CWE in CWE.internal_discrepancy_is_behavioral

theorem observable_discrepancy_equivalent_product_discrepancy_is_behavioral : (
open CWE in ∀ {Run Information Actor Behavior Product : Type} {m : EquivalentProductDifference Run Information Actor Behavior Product}
    (h : ObservableEquivalentProductDiscrepancy m),
ObservableBehavioralDiscrepancy m.behavior
) :=
open CWE in CWE.equivalent_product_discrepancy_is_behavioral

theorem observable_discrepancy_unauthorized_timing_discrepancy_is_discrepancy : (
open CWE in ∀ {Run Information Actor Time : Type} {m : TimingDifference Run Information Actor Time}
    (h : ObservableTimingDiscrepancy m)
    (unauthorized : ∀ actor left right, m.difference.Pair actor left right →
      m.difference.Unauthorized actor left right),
ObservableDiscrepancy m.difference
) :=
open CWE in CWE.unauthorized_timing_discrepancy_is_discrepancy

theorem observable_discrepancy_advance_is_one_tick : (
open CWE CWE.ObservableDiscrepancyRuntime CWE.ObservableDiscrepancyExamples in ∀ (event trace),
(advance event trace).tick = trace.tick + 1 ∧
    (advance event trace).events = trace.events ++ [event]
) :=
open CWE CWE.ObservableDiscrepancyRuntime CWE.ObservableDiscrepancyExamples in CWE.ObservableDiscrepancyRuntime.advance_is_one_tick

theorem observable_discrepancy_run_clock_counts_executed_instructions : (
open CWE CWE.ObservableDiscrepancyRuntime CWE.ObservableDiscrepancyExamples in ∀ (ready : ReadyWorld),
(run ready).tick = (run ready).events.length
) :=
open CWE CWE.ObservableDiscrepancyRuntime CWE.ObservableDiscrepancyExamples in CWE.ObservableDiscrepancyRuntime.run_clock_counts_executed_instructions

theorem observable_discrepancy_run_returns_actual_comparison : (
open CWE CWE.ObservableDiscrepancyRuntime CWE.ObservableDiscrepancyExamples in ∀ (ready : ReadyWorld),
(run ready).result = (ready.storedPassword.isSome && (some ready.world.input.password == ready.storedPassword))
) :=
open CWE CWE.ObservableDiscrepancyRuntime CWE.ObservableDiscrepancyExamples in CWE.ObservableDiscrepancyRuntime.run_returns_actual_comparison

theorem observable_discrepancy_all_programs_have_equivalent_functionality : (
open CWE CWE.ObservableDiscrepancyRuntime CWE.ObservableDiscrepancyExamples in ∀ (left right : Program) (world : World),
(run ⟨world, left⟩).result = (run ⟨world, right⟩).result
) :=
open CWE CWE.ObservableDiscrepancyRuntime CWE.ObservableDiscrepancyExamples in CWE.ObservableDiscrepancyRuntime.all_programs_have_equivalent_functionality

theorem observable_discrepancy_components_really_combine_to_result : (
open CWE CWE.ObservableDiscrepancyRuntime CWE.ObservableDiscrepancyExamples in ∀ (ready : ReadyWorld),
combine (run ready).components = (run ready).result
) :=
open CWE CWE.ObservableDiscrepancyRuntime CWE.ObservableDiscrepancyExamples in CWE.ObservableDiscrepancyRuntime.components_really_combine_to_result

theorem observable_discrepancy_evaluate_done : (
open CWE CWE.ObservableDiscrepancyRuntime CWE.ObservableDiscrepancyExamples in ∀ {catalog request prepared completed}
    (actual : evaluate catalog request = .done prepared completed),
prepare catalog request = .ok prepared ∧ completed = ⟨run prepared.left, run prepared.right⟩
) :=
open CWE CWE.ObservableDiscrepancyRuntime CWE.ObservableDiscrepancyExamples in CWE.ObservableDiscrepancyRuntime.evaluate_done

theorem observable_discrepancy_preparation_completes_before_all_effects : (
open CWE CWE.ObservableDiscrepancyRuntime CWE.ObservableDiscrepancyExamples in ∀ {catalog request prepared}
    (actual : prepare catalog request = .ok prepared),
evaluate catalog request = .done prepared ⟨run prepared.left, run prepared.right⟩
) :=
open CWE CWE.ObservableDiscrepancyRuntime CWE.ObservableDiscrepancyExamples in CWE.ObservableDiscrepancyRuntime.preparation_completes_before_all_effects

theorem observable_discrepancy_different_views_decode_the_two_facts : (
open CWE CWE.ObservableDiscrepancyRuntime CWE.ObservableDiscrepancyExamples in ∀ (first second : Observation) (leftFact rightFact : Information)
    (different : first ≠ second),
decode first second leftFact rightFact first = some leftFact ∧
    decode first second leftFact rightFact second = some rightFact
) :=
open CWE CWE.ObservableDiscrepancyRuntime CWE.ObservableDiscrepancyExamples in CWE.ObservableDiscrepancyRuntime.different_views_decode_the_two_facts

theorem observable_discrepancy_equal_views_decode_no_fact : (
open CWE CWE.ObservableDiscrepancyRuntime CWE.ObservableDiscrepancyExamples in ∀ (observation : Observation) (leftFact rightFact : Information),
∀ observed, decode observation observation leftFact rightFact observed = none
) :=
open CWE CWE.ObservableDiscrepancyRuntime CWE.ObservableDiscrepancyExamples in CWE.ObservableDiscrepancyRuntime.equal_views_decode_no_fact

theorem observable_discrepancy_actual_difference_forms_pair : (
open CWE CWE.ObservableDiscrepancyRuntime CWE.ObservableDiscrepancyExamples in ∀ {catalog request prepared completed}
    (actual : evaluate catalog request = .done prepared completed) (channel : Channel)
    (required : prepared.policy.requiresSame = true) (accessible : allowed prepared.policy channel = true)
    (publicSame : publicView prepared completed .primary = publicView prepared completed .alternate)
    (approvedContrast : contrast prepared.focus prepared.left prepared.right)
    (factsDiffer : fact prepared.focus prepared.left ≠ fact prepared.focus prepared.right)
    (observationsDiffer : view channel completed.left ≠ view channel completed.right),
(model catalog request prepared completed actual channel).Pair prepared.actor .primary .alternate
) :=
open CWE CWE.ObservableDiscrepancyRuntime CWE.ObservableDiscrepancyExamples in CWE.ObservableDiscrepancyRuntime.actual_difference_forms_pair

theorem observable_discrepancy_repaired_preparation_selects_only_repaired_programs : (
open CWE CWE.ObservableDiscrepancyRuntime CWE.ObservableDiscrepancyExamples in ∀ {request prepared}
    (actual : prepare repairedCatalog request = .ok prepared),
prepared.left.program = repaired ∧ prepared.right.program = repaired
) :=
open CWE CWE.ObservableDiscrepancyRuntime CWE.ObservableDiscrepancyExamples in CWE.ObservableDiscrepancyRuntime.repaired_preparation_selects_only_repaired_programs

theorem observable_discrepancy_repaired_view_depends_only_on_public_result : (
open CWE CWE.ObservableDiscrepancyRuntime CWE.ObservableDiscrepancyExamples in ∀ (ready : ReadyWorld) (channel : Channel)
    (program : ready.program = repaired),
view channel (run ready) = uniformView channel (run ready).result
) :=
open CWE CWE.ObservableDiscrepancyRuntime CWE.ObservableDiscrepancyExamples in CWE.ObservableDiscrepancyRuntime.repaired_view_depends_only_on_public_result

theorem observable_discrepancy_repaired_execution_has_no_pair : (
open CWE CWE.ObservableDiscrepancyRuntime CWE.ObservableDiscrepancyExamples in ∀ {request prepared completed}
    (actual : evaluate repairedCatalog request = .done prepared completed),
∀ channel actor left right, ¬ (model repairedCatalog request prepared completed actual channel).Pair actor left right
) :=
open CWE CWE.ObservableDiscrepancyRuntime CWE.ObservableDiscrepancyExamples in CWE.ObservableDiscrepancyRuntime.repaired_execution_has_no_pair

theorem observable_discrepancy_known_authorization_excludes_203 : (
open CWE CWE.ObservableDiscrepancyRuntime CWE.ObservableDiscrepancyExamples in ∀ {catalog request prepared completed}
    (actual : evaluate catalog request = .done prepared completed) (channel : Channel)
    (leftAllowed : prepared.leftAuthorization = true) (rightAllowed : prepared.rightAuthorization = true),
¬ ObservableDiscrepancy (model catalog request prepared completed actual channel)
) :=
open CWE CWE.ObservableDiscrepancyRuntime CWE.ObservableDiscrepancyExamples in CWE.ObservableDiscrepancyRuntime.known_authorization_excludes_203

theorem observable_discrepancy_unavailable_channel_has_no_pair : (
open CWE CWE.ObservableDiscrepancyRuntime CWE.ObservableDiscrepancyExamples in ∀ {catalog request prepared completed}
    (actual : evaluate catalog request = .done prepared completed) (channel : Channel)
    (unavailable : allowed prepared.policy channel = false),
∀ actor left right, ¬ (model catalog request prepared completed actual channel).Pair actor left right
) :=
open CWE CWE.ObservableDiscrepancyRuntime CWE.ObservableDiscrepancyExamples in CWE.ObservableDiscrepancyRuntime.unavailable_channel_has_no_pair

theorem observable_discrepancy_publicly_distinct_conditions_have_no_pair : (
open CWE CWE.ObservableDiscrepancyRuntime CWE.ObservableDiscrepancyExamples in ∀ {catalog request prepared completed}
    (actual : evaluate catalog request = .done prepared completed) (channel : Channel)
    (different : publicView prepared completed .primary ≠ publicView prepared completed .alternate),
∀ actor left right, ¬ (model catalog request prepared completed actual channel).Pair actor left right
) :=
open CWE CWE.ObservableDiscrepancyRuntime CWE.ObservableDiscrepancyExamples in CWE.ObservableDiscrepancyRuntime.publicly_distinct_conditions_have_no_pair

theorem observable_discrepancy_identical_facts_have_no_pair : (
open CWE CWE.ObservableDiscrepancyRuntime CWE.ObservableDiscrepancyExamples in ∀ {catalog request prepared completed}
    (actual : evaluate catalog request = .done prepared completed) (channel : Channel)
    (same : fact prepared.focus prepared.left = fact prepared.focus prepared.right),
∀ actor left right, ¬ (model catalog request prepared completed actual channel).Pair actor left right
) :=
open CWE CWE.ObservableDiscrepancyRuntime CWE.ObservableDiscrepancyExamples in CWE.ObservableDiscrepancyRuntime.identical_facts_have_no_pair

theorem observable_discrepancy_response_discrepancy_requires_outside_sphere : (
open CWE CWE.ObservableDiscrepancyRuntime CWE.ObservableDiscrepancyExamples in ∀ {catalog request prepared completed}
    (actual : evaluate catalog request = .done prepared completed)
    (h : ObservableResponseDiscrepancy (responseModel catalog request prepared completed actual)),
prepared.policy.outsideSphere = true
) :=
open CWE CWE.ObservableDiscrepancyRuntime CWE.ObservableDiscrepancyExamples in CWE.ObservableDiscrepancyRuntime.response_discrepancy_requires_outside_sphere

theorem observable_discrepancy_product_discrepancy_requires_hidden_identity : (
open CWE CWE.ObservableDiscrepancyRuntime CWE.ObservableDiscrepancyExamples in ∀ {catalog request prepared completed}
    (actual : evaluate catalog request = .done prepared completed)
    (h : ObservableEquivalentProductDiscrepancy (productModel catalog request prepared completed actual)),
prepared.policy.hideIdentity = true
) :=
open CWE CWE.ObservableDiscrepancyRuntime CWE.ObservableDiscrepancyExamples in CWE.ObservableDiscrepancyRuntime.product_discrepancy_requires_hidden_identity

theorem observable_discrepancy_timing_discrepancy_requires_security_relevance : (
open CWE CWE.ObservableDiscrepancyRuntime CWE.ObservableDiscrepancyExamples in ∀ {catalog request prepared completed}
    (actual : evaluate catalog request = .done prepared completed)
    (h : ObservableTimingDiscrepancy (timingModel catalog request prepared completed actual)),
prepared.policy.securityRelevant = true
) :=
open CWE CWE.ObservableDiscrepancyRuntime CWE.ObservableDiscrepancyExamples in CWE.ObservableDiscrepancyRuntime.timing_discrepancy_requires_security_relevance

theorem observable_discrepancy_every_result_is_audited : (
open CWE CWE.ObservableDiscrepancyRuntime CWE.ObservableDiscrepancyExamples in ∀ (operation request history),
execute operation request history =
      (operation request, history ++ [⟨request.occurrence, summarize (operation request)⟩])
) :=
open CWE CWE.ObservableDiscrepancyRuntime CWE.ObservableDiscrepancyExamples in CWE.ObservableDiscrepancyRuntime.every_result_is_audited

theorem observable_discrepancy_response_discrepancy_204 : (
open CWE CWE.ObservableDiscrepancyRuntime CWE.ObservableDiscrepancyExamples in ObservableResponseDiscrepancy (responseModel vulnerableCatalog accountRequest accountPrepared accountCompleted account_actual)
) :=
open CWE CWE.ObservableDiscrepancyRuntime CWE.ObservableDiscrepancyExamples in CWE.ObservableDiscrepancyExamples.response_discrepancy_204

theorem observable_discrepancy_behavioral_discrepancy_205 : (
open CWE CWE.ObservableDiscrepancyRuntime CWE.ObservableDiscrepancyExamples in ObservableBehavioralDiscrepancy (behaviorModel vulnerableCatalog accountRequest accountPrepared accountCompleted account_actual .behavior)
) :=
open CWE CWE.ObservableDiscrepancyRuntime CWE.ObservableDiscrepancyExamples in CWE.ObservableDiscrepancyExamples.behavioral_discrepancy_205

theorem observable_discrepancy_internal_behavior_discrepancy_206 : (
open CWE CWE.ObservableDiscrepancyRuntime CWE.ObservableDiscrepancyExamples in ObservableInternalBehavioralDiscrepancy (internalModel vulnerableCatalog accountRequest accountPrepared accountCompleted account_actual)
) :=
open CWE CWE.ObservableDiscrepancyRuntime CWE.ObservableDiscrepancyExamples in CWE.ObservableDiscrepancyExamples.internal_behavior_discrepancy_206

theorem observable_discrepancy_equivalent_product_discrepancy_207 : (
open CWE CWE.ObservableDiscrepancyRuntime CWE.ObservableDiscrepancyExamples in ObservableEquivalentProductDiscrepancy (productModel vulnerableCatalog productRequest productPrepared productCompleted product_actual)
) :=
open CWE CWE.ObservableDiscrepancyRuntime CWE.ObservableDiscrepancyExamples in CWE.ObservableDiscrepancyExamples.equivalent_product_discrepancy_207

theorem observable_discrepancy_timing_discrepancy_208 : (
open CWE CWE.ObservableDiscrepancyRuntime CWE.ObservableDiscrepancyExamples in ObservableTimingDiscrepancy (timingModel vulnerableCatalog accountRequest accountPrepared accountCompleted account_actual)
) :=
open CWE CWE.ObservableDiscrepancyRuntime CWE.ObservableDiscrepancyExamples in CWE.ObservableDiscrepancyExamples.timing_discrepancy_208

theorem observable_discrepancy_actual_response_pair_establishes_203 : (
open CWE CWE.ObservableDiscrepancyRuntime CWE.ObservableDiscrepancyExamples in ObservableDiscrepancy (model vulnerableCatalog accountRequest accountPrepared accountCompleted account_actual .response)
) :=
open CWE CWE.ObservableDiscrepancyRuntime CWE.ObservableDiscrepancyExamples in CWE.ObservableDiscrepancyExamples.actual_response_pair_establishes_203

theorem observable_discrepancy_sensitive_response_pair_links_to_200 : (
open CWE CWE.ObservableDiscrepancyRuntime CWE.ObservableDiscrepancyExamples in ∃ side, ExposureOfSensitiveInformation
      (model vulnerableCatalog accountRequest accountPrepared accountCompleted account_actual .response).exposure side
) :=
open CWE CWE.ObservableDiscrepancyRuntime CWE.ObservableDiscrepancyExamples in CWE.ObservableDiscrepancyExamples.sensitive_response_pair_links_to_200

theorem observable_discrepancy_repaired_is_available_for_both_scenarios : (
open CWE CWE.ObservableDiscrepancyRuntime CWE.ObservableDiscrepancyExamples in evaluate repairedCatalog accountRequest = .done repairedAccount ⟨run repairedAccount.left, run repairedAccount.right⟩ ∧
    evaluate repairedCatalog productRequest = .done repairedProduct ⟨run repairedProduct.left, run repairedProduct.right⟩
) :=
open CWE CWE.ObservableDiscrepancyRuntime CWE.ObservableDiscrepancyExamples in CWE.ObservableDiscrepancyExamples.repaired_is_available_for_both_scenarios

theorem observable_discrepancy_real_costs_and_distinct_views : (
open CWE CWE.ObservableDiscrepancyRuntime CWE.ObservableDiscrepancyExamples in accountCompleted.left.tick = 3 ∧ accountCompleted.right.tick = 5 ∧
    accountCompleted.left.components.map Component.phase = [.lookup] ∧
    accountCompleted.right.components.map Component.phase = [.lookup, .compare] ∧
    accountCompleted.left.behavior = [.close] ∧ accountCompleted.right.behavior = [.progress, .close] ∧
    accountCompleted.left.responses = [[10]] ∧ accountCompleted.right.responses = [[11]]
) :=
open CWE CWE.ObservableDiscrepancyRuntime CWE.ObservableDiscrepancyExamples in CWE.ObservableDiscrepancyExamples.real_costs_and_distinct_views

theorem observable_discrepancy_authorized_timing_is_208_without_203 : (
open CWE CWE.ObservableDiscrepancyRuntime CWE.ObservableDiscrepancyExamples in ∃ (p : Prepared) (c : Completed) (actual : evaluate vulnerableCatalog
      { accountRequest with policy := some {policy with authorization := policy.authorization.map (fun entry => (entry.1, true))} } = .done p c),
    ObservableTimingDiscrepancy (timingModel vulnerableCatalog _ p c actual) ∧
    ¬ ObservableDiscrepancy (model vulnerableCatalog _ p c actual .timing)
) :=
open CWE CWE.ObservableDiscrepancyRuntime CWE.ObservableDiscrepancyExamples in CWE.ObservableDiscrepancyExamples.authorized_timing_is_208_without_203

theorem observable_discrepancy_known_blocked_views_cannot_establish_discrepancy : (
open CWE CWE.ObservableDiscrepancyRuntime CWE.ObservableDiscrepancyExamples in ∃ (p : Prepared) (c : Completed) (actual : evaluate vulnerableCatalog
      { accountRequest with policy := some {policy with responseAccess := false, behaviorAccess := false, internalAccess := false, timingAccess := false} } = .done p c),
      ∀ channel actor left right, ¬ (model vulnerableCatalog _ p c actual channel).Pair actor left right
) :=
open CWE CWE.ObservableDiscrepancyRuntime CWE.ObservableDiscrepancyExamples in CWE.ObservableDiscrepancyExamples.known_blocked_views_cannot_establish_discrepancy

theorem observable_discrepancy_public_inputs_alone_do_not_create_a_discrepancy : (
open CWE CWE.ObservableDiscrepancyRuntime CWE.ObservableDiscrepancyExamples in ∃ (p : Prepared) (c : Completed) (actual : evaluate vulnerableCatalog
      { accountRequest with right := some {present with input := ⟨1, 42⟩} } = .done p c),
      ∀ channel actor left right, ¬ (model vulnerableCatalog _ p c actual channel).Pair actor left right
) :=
open CWE CWE.ObservableDiscrepancyRuntime CWE.ObservableDiscrepancyExamples in CWE.ObservableDiscrepancyExamples.public_inputs_alone_do_not_create_a_discrepancy

theorem observable_discrepancy_publicly_released_success_difference_is_not_a_discrepancy : (
open CWE CWE.ObservableDiscrepancyRuntime CWE.ObservableDiscrepancyExamples in ∃ (p : Prepared) (c : Completed) (actual : evaluate vulnerableCatalog
      { accountRequest with left := some {absent with input := ⟨1, 123⟩}, right := some {present with input := ⟨1, 123⟩} } = .done p c),
      c.left.result = false ∧ c.right.result = true ∧
      ∀ channel actor left right, ¬ (model vulnerableCatalog _ p c actual channel).Pair actor left right
) :=
open CWE CWE.ObservableDiscrepancyRuntime CWE.ObservableDiscrepancyExamples in CWE.ObservableDiscrepancyExamples.publicly_released_success_difference_is_not_a_discrepancy

theorem observable_discrepancy_unrelated_observable_difference_does_not_reveal_selected_fact : (
open CWE CWE.ObservableDiscrepancyRuntime CWE.ObservableDiscrepancyExamples in ∃ (p : Prepared) (actual : evaluate vulnerableCatalog {productRequest with focus := some .account} = .done p productCompleted),
      ∀ channel actor left right, ¬ (model vulnerableCatalog _ p productCompleted actual channel).Pair actor left right
) :=
open CWE CWE.ObservableDiscrepancyRuntime CWE.ObservableDiscrepancyExamples in CWE.ObservableDiscrepancyExamples.unrelated_observable_difference_does_not_reveal_selected_fact

theorem observable_discrepancy_public_product_identity_excludes_207 : (
open CWE CWE.ObservableDiscrepancyRuntime CWE.ObservableDiscrepancyExamples in ∃ (p : Prepared) (actual : evaluate vulnerableCatalog
      {productRequest with policy := some {policy with hideIdentity := false}} = .done p productCompleted),
      ¬ ObservableEquivalentProductDiscrepancy (productModel vulnerableCatalog _ p productCompleted actual)
) :=
open CWE CWE.ObservableDiscrepancyRuntime CWE.ObservableDiscrepancyExamples in CWE.ObservableDiscrepancyExamples.public_product_identity_excludes_207

theorem observable_discrepancy_all_unknown_or_ambiguous_evidence_is_explicit : (
open CWE CWE.ObservableDiscrepancyRuntime CWE.ObservableDiscrepancyExamples in evaluate vulnerableCatalog {accountRequest with left := none} = .error .unknownLeft ∧
    evaluate vulnerableCatalog {accountRequest with right := none} = .error .unknownRight ∧
    evaluate vulnerableCatalog {accountRequest with actor := none} = .error .unknownActor ∧
    evaluate vulnerableCatalog {accountRequest with focus := none} = .error .unknownFocus ∧
    evaluate vulnerableCatalog {accountRequest with policy := none} = .error .unknownPolicy ∧
    evaluate vulnerableCatalog {accountRequest with actor := some 9} = .error .actorMismatch ∧
    evaluate [] accountRequest = .error .unknownProduct ∧
    evaluate (vulnerableCatalog ++ [(0, leaky)]) accountRequest = .error .ambiguousProduct ∧
    evaluate vulnerableCatalog {accountRequest with right := some {present with accounts := [(1, 123), (1, 123)]}} = .error .ambiguousAccount ∧
    evaluate vulnerableCatalog {accountRequest with policy := some {policy with authorization := []}} = .error .unknownAuthorization ∧
    evaluate vulnerableCatalog {accountRequest with policy := some {policy with authorization := policy.authorization ++ [((7, .account false), false)]}} = .error .ambiguousAuthorization
) :=
open CWE CWE.ObservableDiscrepancyRuntime CWE.ObservableDiscrepancyExamples in CWE.ObservableDiscrepancyExamples.all_unknown_or_ambiguous_evidence_is_explicit

end VulnologyTests.Proofs.ObservableDiscrepancyExamples
