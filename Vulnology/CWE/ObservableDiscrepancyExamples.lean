import Vulnology.Mod.ObservableDiscrepancyRuntime

namespace CWE.ObservableDiscrepancyExamples
open ObservableDiscrepancyRuntime

def leaky : Program := ⟨true, false, true, none⟩
def fingerprinted : Program := { leaky with fingerprint := some 41 }
def vulnerableCatalog : Catalog := [(0, leaky), (1, fingerprinted)]
def input : Input := ⟨1, 0⟩
def absent : World := ⟨0, [], input⟩
def present : World := ⟨0, [(1, 123)], input⟩
def otherProduct : World := { absent with product := 1 }
def policy : Policy where
  actor := 7
  requiresSame := true
  hideIdentity := true
  outsideSphere := true
  sensitive := true
  securityRelevant := true
  responseAccess := true
  behaviorAccess := true
  internalAccess := true
  timingAccess := true
  authorization := [((7, .account false), false), ((7, .account true), false),
    ((7, .product 0), false), ((7, .product 1), false)]
def accountRequest : Request := ⟨8, some absent, some present, some 7, some .account, some policy⟩
def productRequest : Request := { accountRequest with right := some otherProduct, focus := some .product }
def accountPrepared : Prepared :=
  ⟨⟨absent, leaky⟩, ⟨present, leaky⟩, 7, .account, policy, false, false⟩
def productPrepared : Prepared :=
  ⟨⟨absent, leaky⟩, ⟨otherProduct, fingerprinted⟩, 7, .product, policy, false, false⟩
def accountCompleted : Completed := ⟨run accountPrepared.left, run accountPrepared.right⟩
def productCompleted : Completed := ⟨run productPrepared.left, run productPrepared.right⟩
theorem account_actual : evaluate vulnerableCatalog accountRequest = .done accountPrepared accountCompleted := rfl
theorem product_actual : evaluate vulnerableCatalog productRequest = .done productPrepared productCompleted := rfl

theorem account_pair (channel : Channel)
    (different : view channel accountCompleted.left ≠ view channel accountCompleted.right) :
    (model vulnerableCatalog accountRequest accountPrepared accountCompleted account_actual channel).Pair 7 .primary .alternate := by
  exact actual_difference_forms_pair account_actual channel rfl (by cases channel <;> rfl) rfl rfl (by decide) different

theorem response_discrepancy_204 :
    ObservableResponseDiscrepancy (responseModel vulnerableCatalog accountRequest accountPrepared accountCompleted account_actual) := by
  have pair := account_pair .response (by decide)
  exact ⟨7, .primary, .alternate, view .response accountCompleted.left, view .response accountCompleted.right,
    pair, ⟨rfl, rfl⟩, trivial, trivial, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, trivial, trivial, rfl, rfl, rfl, rfl⟩

theorem behavioral_discrepancy_205 :
    ObservableBehavioralDiscrepancy (behaviorModel vulnerableCatalog accountRequest accountPrepared accountCompleted account_actual .behavior) := by
  have pair := account_pair .behavior (by decide)
  exact ⟨7, .primary, .alternate, view .behavior accountCompleted.left, view .behavior accountCompleted.right,
    pair, ⟨rfl, rfl⟩, trivial, rfl, rfl, rfl, rfl⟩

theorem internal_behavior_discrepancy_206 :
    ObservableInternalBehavioralDiscrepancy (internalModel vulnerableCatalog accountRequest accountPrepared accountCompleted account_actual) := by
  have pair := account_pair .internal (by decide)
  refine ⟨7, .primary, .alternate, view .internal accountCompleted.left, view .internal accountCompleted.right,
    pair, ⟨rfl, rfl⟩, trivial, Or.inr (by decide), ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact components_really_combine_to_result accountPrepared.left
  · exact components_really_combine_to_result accountPrepared.right

theorem equivalent_product_discrepancy_207 :
    ObservableEquivalentProductDiscrepancy (productModel vulnerableCatalog productRequest productPrepared productCompleted product_actual) := by
  have pair := actual_difference_forms_pair product_actual .behavior rfl rfl rfl rfl (by decide) (by decide)
  refine ⟨7, .primary, .alternate, view .behavior productCompleted.left, view .behavior productCompleted.right,
    pair, ⟨rfl, rfl⟩, rfl, ?_, ?_, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · change ProductImplementation.mk 0 leaky ≠ ProductImplementation.mk 1 fingerprinted
    decide
  · exact all_programs_have_equivalent_functionality leaky fingerprinted

theorem timing_discrepancy_208 :
    ObservableTimingDiscrepancy (timingModel vulnerableCatalog accountRequest accountPrepared accountCompleted account_actual) := by
  have pair := account_pair .timing (by decide)
  exact ⟨7, .primary, .alternate, pair, trivial, trivial, ⟨rfl, Or.inl rfl⟩, ⟨rfl, Or.inr rfl⟩,
    rfl, rfl, by change Observation.timing 3 ≠ Observation.timing 5; decide⟩

theorem actual_response_pair_establishes_203 :
    ObservableDiscrepancy (model vulnerableCatalog accountRequest accountPrepared accountCompleted account_actual .response) :=
  response_discrepancy_is_discrepancy response_discrepancy_204

theorem sensitive_response_pair_links_to_200 :
    ∃ side, ExposureOfSensitiveInformation
      (model vulnerableCatalog accountRequest accountPrepared accountCompleted account_actual .response).exposure side := by
  apply discrepancy_exposes_sensitive_fact actual_response_pair_establishes_203
  intro side
  cases side
  · exact ⟨rfl, Or.inl rfl⟩
  · exact ⟨rfl, Or.inr rfl⟩

def repairedAccount : Prepared := { accountPrepared with
  left := { accountPrepared.left with program := repaired },
  right := { accountPrepared.right with program := repaired } }
def repairedProduct : Prepared := { productPrepared with
  left := { productPrepared.left with program := repaired },
  right := { productPrepared.right with program := repaired } }

theorem repaired_is_available_for_both_scenarios :
    evaluate repairedCatalog accountRequest = .done repairedAccount ⟨run repairedAccount.left, run repairedAccount.right⟩ ∧
    evaluate repairedCatalog productRequest = .done repairedProduct ⟨run repairedProduct.left, run repairedProduct.right⟩ := ⟨rfl, rfl⟩

theorem real_costs_and_distinct_views :
    accountCompleted.left.tick = 3 ∧ accountCompleted.right.tick = 5 ∧
    accountCompleted.left.components.map Component.phase = [.lookup] ∧
    accountCompleted.right.components.map Component.phase = [.lookup, .compare] ∧
    accountCompleted.left.behavior = [.close] ∧ accountCompleted.right.behavior = [.progress, .close] ∧
    accountCompleted.left.responses = [[10]] ∧ accountCompleted.right.responses = [[11]] := by decide

theorem authorized_timing_is_208_without_203 :
    ∃ (p : Prepared) (c : Completed) (actual : evaluate vulnerableCatalog
      { accountRequest with policy := some {policy with authorization := policy.authorization.map (fun entry => (entry.1, true))} } = .done p c),
    ObservableTimingDiscrepancy (timingModel vulnerableCatalog _ p c actual) ∧
    ¬ ObservableDiscrepancy (model vulnerableCatalog _ p c actual .timing) := by
  let publicPolicy : Policy := {policy with authorization := policy.authorization.map (fun entry => (entry.1, true))}
  let req := {accountRequest with policy := some publicPolicy}
  let p := {accountPrepared with policy := publicPolicy, leftAuthorization := true, rightAuthorization := true}
  have actual : evaluate vulnerableCatalog req = .done p accountCompleted := rfl
  have pair := actual_difference_forms_pair actual .timing rfl rfl rfl rfl (by decide) (by decide)
  refine ⟨p, accountCompleted, actual, ?_, known_authorization_excludes_203 actual .timing rfl rfl⟩
  exact ⟨7, .primary, .alternate, pair, trivial, trivial, ⟨rfl, Or.inl rfl⟩, ⟨rfl, Or.inr rfl⟩,
    rfl, rfl, by change Observation.timing 3 ≠ Observation.timing 5; decide⟩

theorem known_blocked_views_cannot_establish_discrepancy :
    ∃ (p : Prepared) (c : Completed) (actual : evaluate vulnerableCatalog
      { accountRequest with policy := some {policy with responseAccess := false, behaviorAccess := false, internalAccess := false, timingAccess := false} } = .done p c),
      ∀ channel actor left right, ¬ (model vulnerableCatalog _ p c actual channel).Pair actor left right := by
  let privatePolicy : Policy := {policy with responseAccess := false, behaviorAccess := false, internalAccess := false, timingAccess := false}
  let req := {accountRequest with policy := some privatePolicy}
  let p := {accountPrepared with policy := privatePolicy}
  have actual : evaluate vulnerableCatalog req = .done p accountCompleted := rfl
  refine ⟨p, accountCompleted, actual, ?_⟩
  intro channel
  exact unavailable_channel_has_no_pair actual channel (by cases channel <;> rfl)

theorem public_inputs_alone_do_not_create_a_discrepancy :
    ∃ (p : Prepared) (c : Completed) (actual : evaluate vulnerableCatalog
      { accountRequest with right := some {present with input := ⟨1, 42⟩} } = .done p c),
      ∀ channel actor left right, ¬ (model vulnerableCatalog _ p c actual channel).Pair actor left right := by
  let req := {accountRequest with right := some {present with input := ⟨1, 42⟩}}
  let p := {accountPrepared with right := {accountPrepared.right with world := {present with input := ⟨1, 42⟩}}}
  let c := Completed.mk (run p.left) (run p.right)
  have actual : evaluate vulnerableCatalog req = .done p c := rfl
  refine ⟨p, c, actual, ?_⟩
  intro channel
  apply publicly_distinct_conditions_have_no_pair actual channel
  decide +revert

theorem publicly_released_success_difference_is_not_a_discrepancy :
    ∃ (p : Prepared) (c : Completed) (actual : evaluate vulnerableCatalog
      { accountRequest with left := some {absent with input := ⟨1, 123⟩}, right := some {present with input := ⟨1, 123⟩} } = .done p c),
      c.left.result = false ∧ c.right.result = true ∧
      ∀ channel actor left right, ¬ (model vulnerableCatalog _ p c actual channel).Pair actor left right := by
  let req := {accountRequest with left := some {absent with input := ⟨1, 123⟩}, right := some {present with input := ⟨1, 123⟩}}
  let p : Prepared := { accountPrepared with
    left := {accountPrepared.left with world := {absent with input := ⟨1, 123⟩}}
    right := {accountPrepared.right with world := {present with input := ⟨1, 123⟩}}
  }
  let c := Completed.mk (run p.left) (run p.right)
  have actual : evaluate vulnerableCatalog req = .done p c := rfl
  refine ⟨p, c, actual, rfl, rfl, ?_⟩
  intro channel
  apply publicly_distinct_conditions_have_no_pair actual channel
  decide +revert

theorem unrelated_observable_difference_does_not_reveal_selected_fact :
    ∃ (p : Prepared) (actual : evaluate vulnerableCatalog {productRequest with focus := some .account} = .done p productCompleted),
      ∀ channel actor left right, ¬ (model vulnerableCatalog _ p productCompleted actual channel).Pair actor left right := by
  let p := {productPrepared with focus := .account}
  have actual : evaluate vulnerableCatalog {productRequest with focus := some .account} = .done p productCompleted := rfl
  refine ⟨p, actual, ?_⟩
  intro channel
  exact identical_facts_have_no_pair actual channel rfl

theorem public_product_identity_excludes_207 :
    ∃ (p : Prepared) (actual : evaluate vulnerableCatalog
      {productRequest with policy := some {policy with hideIdentity := false}} = .done p productCompleted),
      ¬ ObservableEquivalentProductDiscrepancy (productModel vulnerableCatalog _ p productCompleted actual) := by
  let p := {productPrepared with policy := {policy with hideIdentity := false}}
  have actual : evaluate vulnerableCatalog {productRequest with policy := some {policy with hideIdentity := false}} = .done p productCompleted := rfl
  refine ⟨p, actual, ?_⟩
  intro discrepancy
  have required := product_discrepancy_requires_hidden_identity actual discrepancy
  cases required

theorem all_unknown_or_ambiguous_evidence_is_explicit :
    evaluate vulnerableCatalog {accountRequest with left := none} = .error .unknownLeft ∧
    evaluate vulnerableCatalog {accountRequest with right := none} = .error .unknownRight ∧
    evaluate vulnerableCatalog {accountRequest with actor := none} = .error .unknownActor ∧
    evaluate vulnerableCatalog {accountRequest with focus := none} = .error .unknownFocus ∧
    evaluate vulnerableCatalog {accountRequest with policy := none} = .error .unknownPolicy ∧
    evaluate vulnerableCatalog {accountRequest with actor := some 9} = .error .actorMismatch ∧
    evaluate [] accountRequest = .error .unknownProduct ∧
    evaluate (vulnerableCatalog ++ [(0, leaky)]) accountRequest = .error .ambiguousProduct ∧
    evaluate vulnerableCatalog {accountRequest with right := some {present with accounts := [(1, 123), (1, 123)]}} = .error .ambiguousAccount ∧
    evaluate vulnerableCatalog {accountRequest with policy := some {policy with authorization := []}} = .error .unknownAuthorization ∧
    evaluate vulnerableCatalog {accountRequest with policy := some {policy with authorization := policy.authorization ++ [((7, .account false), false)]}} = .error .ambiguousAuthorization := by decide


end CWE.ObservableDiscrepancyExamples
