import Vulnology.CWE.ComparisonProtocol

namespace CWE.ComparisonExamples

open ComparisonProtocol

abbrev same : Request := ⟨40, ⟨1, 7, 8⟩, ⟨1, 7, 8⟩, true⟩
abbrev crossTenant : Request := { same with right := ⟨2, 7, 8⟩ }
abbrev sameDisplay : Request := { same with right := ⟨2, 9, 8⟩ }
abbrev sameIdentity : Request := { same with right := ⟨1, 7, 99⟩ }

theorem missing_all (request : Request) : ComparisonWithMissingFactors (model missingTenant request) () := by
  refine ⟨⟨evaluate missingTenant.expression request, trivial, ?_, rfl⟩,
    ⟨.tenant, .identifier, by decide, Or.inl rfl, Or.inr rfl⟩,
    .tenant, Or.inl rfl, ?_⟩
  · simp [model, missingTenant, ComparisonProtocol.compare, evaluate, checkedFactors, checkFactor, ComparisonProtocol.read, characteristic]
  · simp [model, Examined, missingTenant, ComparisonProtocol.compare, evaluate, checkedFactors, checkFactor, characteristic, ComparisonProtocol.read]

theorem wrong_all (request : Request) : ComparisonUsingWrongFactors (model wrongDisplay request) () := by
  refine ⟨⟨evaluate wrongDisplay.expression request, trivial, ?_, rfl⟩, .display, ?_, ?_⟩
  · simp [model, wrongDisplay, ComparisonProtocol.compare, evaluate, checkedFactors, checkFactor, ComparisonProtocol.read, characteristic]
  · simp [model, Examined, wrongDisplay, ComparisonProtocol.compare, evaluate, checkedFactors, checkFactor, ComparisonProtocol.read, characteristic]
  · exact fun impossible => impossible rfl

theorem missing_relevant_697 (request : Request) (relevant : request.securityRelevant = true) :
    IncorrectComparison (model missingTenant request).comparison () := by
  apply missingFactors_with_contract_implies_incorrectComparison relevant _ (missing_all request)
  intro evaluated performed correct factor required
  have same : evaluate missingTenant.expression request = evaluated := Option.some.inj performed.2.2
  subst evaluated
  exact correct.2.2.1 factor required

theorem wrong_relevant_697 (request : Request) (relevant : request.securityRelevant = true) :
    IncorrectComparison (model wrongDisplay request).comparison () := by
  apply wrongFactors_with_contract_implies_incorrectComparison relevant _ (wrong_all request)
  intro evaluated performed correct factor examined
  have same : evaluate wrongDisplay.expression request = evaluated := Option.some.inj performed.2.2
  subst evaluated
  rcases examined with ⟨observation, present, sameFactor⟩
  change characteristic factor ≠ .display
  rw [← sameFactor]
  exact (correct.2.2.2.1 observation present).2.2

theorem missing_even_when_result_correct :
    ComparisonWithMissingFactors (model missingTenant same) () ∧
    (run missingTenant same).verdict = true ∧ IdentityEqual same.left same.right :=
  ⟨missing_all same, rfl, rfl, rfl⟩

theorem cross_tenant_incorrect_acceptance :
    (run missingTenant crossTenant).verdict = true ∧ ¬ IdentityEqual crossTenant.left crossTenant.right :=
  ⟨rfl, by simp [IdentityEqual, crossTenant, same]⟩

theorem wrong_display_incorrect_acceptance :
    (run wrongDisplay sameDisplay).verdict = true ∧ ¬ IdentityEqual sameDisplay.left sameDisplay.right :=
  ⟨rfl, by simp [IdentityEqual, sameDisplay, same]⟩

theorem wrong_display_incorrect_rejection :
    (run wrongDisplay sameIdentity).verdict = false ∧ IdentityEqual sameIdentity.left sameIdentity.right :=
  ⟨rfl, rfl, rfl⟩

theorem wrong_and_missing_coexist (request : Request) :
    ComparisonWithMissingFactors (model wrongDisplay request) () ∧
      ComparisonUsingWrongFactors (model wrongDisplay request) () := by
  refine ⟨?_, wrong_all request⟩
  refine ⟨⟨evaluate wrongDisplay.expression request, trivial, ?_, rfl⟩,
    ⟨.tenant, .identifier, by decide, Or.inl rfl, Or.inr rfl⟩,
    .tenant, Or.inl rfl, ?_⟩
  · simp [model, wrongDisplay, ComparisonProtocol.compare, evaluate, checkedFactors, checkFactor, ComparisonProtocol.read, characteristic]
  · simp [model, Examined, wrongDisplay, ComparisonProtocol.compare, evaluate, checkedFactors, checkFactor, characteristic, ComparisonProtocol.read]

theorem nonsecurity_not_697 (program : Program) (request : Request)
    (irrelevant : request.securityRelevant = false) :
    ¬ IncorrectComparison (model program request).comparison () := by
  rintro ⟨relevant, _⟩
  change request.securityRelevant = true at relevant
  rw [irrelevant] at relevant
  cases relevant

theorem nonsecurity_still_missing :
    ComparisonWithMissingFactors (model missingTenant { same with securityRelevant := false }) () ∧
    ¬ IncorrectComparison (model missingTenant { same with securityRelevant := false }).comparison () :=
  ⟨missing_all _, nonsecurity_not_697 _ _ rfl⟩

theorem optional_factor_not_wrong (request : Request) :
    ¬ ComparisonUsingWrongFactors (model withOptionalFactor request) () := by
  apply permittedFactors_exclude_wrongComparisonFactors
  intro factor examined
  cases factor <;> simp_all [model, Examined, Permitted, withOptionalFactor, ComparisonProtocol.compare, evaluate, checkedFactors, checkFactor, characteristic, ComparisonProtocol.read]

theorem single_required_not_1023 (request : Request) :
    ¬ ComparisonWithMissingFactors
      { model missingTenant request with required := fun _ factor => factor = .identifier } () := by
  rintro ⟨_, ⟨first, second, distinct, firstRequired, secondRequired⟩, _⟩
  exact distinct (firstRequired.trans secondRequired.symm)

theorem no_execution_not_1023 (request : Request) :
    ¬ ComparisonWithMissingFactors
      { model missingTenant request with comparison :=
        { (model missingTenant request).comparison with result := fun _ => none } } () := by
  rintro ⟨⟨_, _, _, impossible⟩, _⟩
  cases impossible

theorem no_execution_not_1025 (request : Request) :
    ¬ ComparisonUsingWrongFactors
      { model wrongDisplay request with comparison :=
        { (model wrongDisplay request).comparison with result := fun _ => none } } () := by
  rintro ⟨⟨_, _, _, impossible⟩, _⟩
  cases impossible

theorem inverted_is_incorrect (request : Request) (relevant : request.securityRelevant = true) :
    IncorrectComparison (model invertResult request).comparison () := by
  refine ⟨relevant, evaluate invertResult.expression request, ⟨trivial, ?_, rfl⟩, ?_⟩
  · simp [model, invertResult, repaired, ComparisonProtocol.compare, evaluate, checkedFactors, checkFactor, ComparisonProtocol.read, characteristic]
  · rintro ⟨_, _, correct⟩
    have agrees := correct.2.2
    have repairedAgrees := (repaired_correct request).2.2
    change Decision.Agrees (IdentityEqual request.left request.right)
      (!(evaluate repaired.expression request).verdict) at agrees
    cases result : (evaluate repaired.expression request).verdict <;>
      simp_all [Decision.Agrees]

theorem missing_left_audited (operation history) :
    execute operation ⟨7, none, some same.right, true⟩ history =
      (.error .missingLeft, history ++ [⟨7, .error .missingLeft⟩]) := rfl

theorem missing_right_audited (operation history) :
    execute operation ⟨7, some same.left, none, true⟩ history =
      (.error .missingRight, history ++ [⟨7, .error .missingRight⟩]) := rfl

theorem erased_report_no_697 (request : Request) :
    ¬ IncorrectComparison (model eraseReport request).comparison () := repaired_no_697 request

theorem erased_report_no_1023 (request : Request) :
    ¬ ComparisonWithMissingFactors (model eraseReport request) () := repaired_no_1023 request

theorem erased_report_still_compares (request : Request) :
    (run eraseReport request).observations = [] ∧
    Examined (evaluate eraseReport.expression request) .tenant ∧
    Examined (evaluate eraseReport.expression request) .identifier :=
  ⟨rfl, (repaired_correct request).1 _ (Or.inl rfl), (repaired_correct request).1 _ (Or.inr rfl)⟩

theorem erased_report_fails_complete_refinement (request : Request) :
    run eraseReport request ≠ run repaired request := by
  intro sameOutput
  have sameObservations := congrArg Output.observations sameOutput
  simp [run, eraseReport, repaired, ComparisonProtocol.compare, evaluate, checkedFactors, checkFactor, report] at sameObservations

theorem unused_display_report_not_wrong (request : Request) :
    ComparisonProtocol.read request .display ∈ (run unrelatedDisplayReport request).observations ∧
    ¬ ComparisonUsingWrongFactors (model unrelatedDisplayReport request) () := by
  refine ⟨?_, repaired_no_1025 request⟩
  simp [run, unrelatedDisplayReport, repaired, ComparisonProtocol.compare, evaluate, checkedFactors, checkFactor, report]

theorem constant_has_no_actual_comparison (request : Request) :
    ¬ ∃ evaluated, (model constantWithReadReport request).comparison.Performed () evaluated := by
  rintro ⟨_, _, reached, _⟩
  change false = true at reached
  cases reached

theorem constant_report_no_697 (request : Request) :
    ¬ IncorrectComparison (model constantWithReadReport request).comparison () := by
  rintro ⟨_, evaluated, performed, _⟩
  exact constant_has_no_actual_comparison request ⟨evaluated, performed⟩

theorem constant_report_no_1023 (request : Request) :
    ¬ ComparisonWithMissingFactors (model constantWithReadReport request) () := by
  rintro ⟨performed, _⟩
  exact constant_has_no_actual_comparison request performed

theorem constant_report_no_1025 (request : Request) :
    ¬ ComparisonUsingWrongFactors (model constantWithReadReport request) () := by
  rintro ⟨performed, _⟩
  exact constant_has_no_actual_comparison request performed

theorem reads_do_not_create_actual_factors (request : Request) :
    (run constantWithReadReport request).observations ≠ [] ∧
    ∀ factor, ¬ Examined (evaluate constantWithReadReport.expression request) factor := by
  constructor
  · simp [run, constantWithReadReport, evaluate, report]
  · intro factor
    simp [Examined, constantWithReadReport, evaluate]

theorem alias_correct (request : Request) : Correct request (evaluate viaAlias.expression request) := by
  refine ⟨?_, ?_, ?_⟩
  · intro factor required
    rcases required with rfl | rfl <;> simp [Examined, viaAlias, ComparisonProtocol.compare, evaluate, checkedFactors, checkFactor, characteristic, ComparisonProtocol.read]
  · intro observation present
    simp only [viaAlias, ComparisonProtocol.compare, evaluate, checkedFactors, List.mem_cons, List.not_mem_nil, or_false] at present
    rcases present with rfl | rfl <;> simp [checkFactor, ComparisonProtocol.read, Permitted, characteristic]
  · simp [Decision.Agrees, IdentityEqual, viaAlias, ComparisonProtocol.compare, evaluate, checkedFactors, checkFactor, ComparisonProtocol.read, value, Observation.equal]

theorem alias_no_1023 (request : Request) :
    ¬ ComparisonWithMissingFactors (model viaAlias request) () :=
  correct_excludes_1023 _ _ (alias_correct request)

theorem report_cannot_hide_wrong_factor (request : Request) :
    ComparisonUsingWrongFactors (model { wrongDisplay with reporting := .erase } request) () := wrong_all request

theorem report_cannot_supply_missing_factor (request : Request) :
    ComparisonWithMissingFactors
      (model { missingTenant with reporting := .appendReads [.tenant] } request) () := missing_all request

theorem no_factors_still_performed (request : Request) :
    ∃ evaluated, (model noFactors request).comparison.Performed () evaluated :=
  ⟨evaluate noFactors.expression request, trivial, rfl, rfl⟩

theorem no_factors_checks_none (request : Request) :
    ∀ factor, ¬ Examined (evaluate noFactors.expression request) factor := by
  intro factor
  simp [Examined, noFactors, ComparisonProtocol.compare, evaluate, checkedFactors]

theorem no_factors_missing_all (request : Request) :
    ComparisonWithMissingFactors (model noFactors request) () :=
  ⟨no_factors_still_performed request,
    ⟨.tenant, .identifier, by decide, Or.inl rfl, Or.inr rfl⟩,
    .tenant, Or.inl rfl, no_factors_checks_none request .tenant⟩

theorem no_factors_relevant_697 (request : Request) (relevant : request.securityRelevant = true) :
    IncorrectComparison (model noFactors request).comparison () := by
  apply missingFactors_with_contract_implies_incorrectComparison relevant _ (no_factors_missing_all request)
  intro evaluated performed correct factor required
  have same : evaluate noFactors.expression request = evaluated := Option.some.inj performed.2.2
  subst evaluated
  exact correct.2.2.1 factor required

end CWE.ComparisonExamples
