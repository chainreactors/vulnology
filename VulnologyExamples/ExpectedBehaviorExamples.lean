import Vulnology.CWE.ExpectedBehaviorSource
import Vulnology.CWE.ExpectedBehaviorRelations

namespace CWE.ExpectedBehaviorExamples

def ordinaryDeviation : InputInterpretation Unit Unit Unit Nat where
  inScope _ := True
  interprets _ _ _ actual := actual = 2
  intended _ _ _ expected := expected = 1
  securityDifference _ _ _ _ _ := False

theorem ordinary_deviation_can_violate_specification_without_115 :
    ExpectedBehaviorViolation ordinaryDeviation.specifiedBehavior () ∧
      ¬ MisinterpretationOfInput ordinaryDeviation () := by
  refine ⟨⟨True.intro, (), (), 2, ⟨1, rfl⟩, rfl, by change 2 ≠ 1; decide⟩, ?_⟩
  apply security_equivalent_interpretations_exclude_115
  intro _ _ _ _ _ _
  exact id

def alternatives : SpecifiedBehavior.Model Unit Unit Unit Nat where
  inScope _ := True
  specified _ _ _ := True
  performs _ _ _ actual := actual = 2
  conforms _ _ _ actual := actual = 1 ∨ actual = 2

theorem another_acceptable_result_is_not_a_violation :
    ¬ ExpectedBehaviorViolation alternatives () := by
  apply SpecifiedBehavior.conforming_performances_exclude_violation
  intro _ _ actual _ performed
  exact Or.inr performed

theorem absent_specification_is_not_a_forbidden_result_specification :
    ¬ ExpectedBehaviorViolation
      { alternatives with specified := fun _ _ _ => False, conforms := fun _ _ _ _ => False } () := by
  apply SpecifiedBehavior.absent_specifications_exclude_attribution
  intro _ _
  exact id

theorem an_explicitly_forbidden_performance_can_violate_specification :
    ExpectedBehaviorViolation { alternatives with conforms := fun _ _ _ _ => False } () :=
  ⟨True.intro, (), (), 2, True.intro, rfl, id⟩

theorem unobserved_performance_does_not_supply_a_witness :
    ¬ ExpectedBehaviorViolation
      ({ alternatives with performs := fun _ _ _ _ => False, conforms := fun _ _ _ _ => False } :
        SpecifiedBehavior.Model Unit Unit Unit Nat) () := by
  apply SpecifiedBehavior.absent_performances_exclude_attribution
  intro _ _ _
  exact id

def nondeterministic : SpecifiedBehavior.Model Unit Unit Unit Nat where
  inScope _ := True
  specified _ _ _ := True
  performs _ _ _ actual := actual = 1 ∨ actual = 2
  conforms _ _ _ actual := actual = 1

theorem one_conforming_performance_does_not_prove_all_behavior_conforms :
    nondeterministic.performs () () () 1 ∧ nondeterministic.conforms () () () 1 ∧
      ExpectedBehaviorViolation nondeterministic () :=
  ⟨Or.inl rfl, rfl, True.intro, (), (), 2, True.intro, Or.inr rfl, by change 2 ≠ 1; decide⟩

def differentSubjects : SpecifiedBehavior.Model Unit Nat Unit Nat where
  inScope _ := True
  specified _ subject _ := subject = 1
  performs _ subject _ actual := subject = 2 ∧ actual = 3
  conforms _ _ _ _ := False

theorem another_subject_specification_cannot_be_borrowed :
    ¬ ExpectedBehaviorViolation differentSubjects () := by
  rintro ⟨_, subject, _, _, specified, performed, _⟩
  have impossible : (1 : Nat) = 2 := specified.symm.trans performed.1
  cases impossible

def differentScenarios : SpecifiedBehavior.Model Unit Unit Nat Nat where
  inScope _ := True
  specified _ _ scenario := scenario = 1
  performs _ _ scenario actual := scenario = 2 ∧ actual = 3
  conforms _ _ _ _ := False

theorem another_scenario_specification_cannot_be_borrowed :
    ¬ ExpectedBehaviorViolation differentScenarios () := by
  rintro ⟨_, _, scenario, _, specified, performed, _⟩
  have impossible : (1 : Nat) = 2 := specified.symm.trans performed.1
  cases impossible

theorem unknown_claim_observation_is_not_a_contradiction :
    ¬ ExpectedBehaviorViolation
      (ClaimObservation.specifiedBehavior [⟨"label", (), "blue", (5 : Nat)⟩]
        ⟨"label", fun () => none⟩) () := by
  change ¬ SpecifiedBehavior.Violation _ _
  rw [ClaimObservation.specification_violation_iff_contradicted]
  simp [ClaimObservation.Contradicted, ClaimObservation.Claim.contradicted_iff]

theorem unrelated_design_does_not_override_approved_specification :
    InconsistencyBetweenImplementationAndDocumentedDesign
      (⟨[⟨"label", (), "green", (5 : Nat)⟩]⟩ : DesignConsistency.Design String Unit String Nat)
      ⟨"label", fun () => some "blue"⟩ ∧
    ¬ ExpectedBehaviorViolation
      (ClaimObservation.specifiedBehavior [⟨"label", (), "blue", (8 : Nat)⟩]
        ⟨"label", fun () => some "blue"⟩) () := by
  constructor
  · decide
  · change ¬ SpecifiedBehavior.Violation _ _
    rw [ClaimObservation.specification_violation_iff_contradicted]
    decide

open ExpectedBehavior.Source

set_option maxRecDepth 2048

abbrev source := "function label(): string { return \"blue\"; }"
abbrev specification (value : String) := "# witness behavior specification/1\nlanguage: typescript\n" ++
  "source-sha256: example\ncallable: label\nreturn: \"" ++ value ++ "\"\n"
abbrev input : Input := ⟨⟨"typescript", "example", "label"⟩, source, some (specification "green")⟩
abbrev report : ConstantReturnSource.Report :=
  ⟨"witness-constant-return-source/1", "typescript", "example", "label", ⟨0, source.utf8ByteSize⟩⟩
abbrev history : List (AuditedEvaluation.Audit (Except Failure Bool)) := [⟨3, .error .unknownSpecification⟩]

theorem source_deviation_is_audited :
    execute 9 report input history = (.ok true, history ++ [⟨9, .ok true⟩]) := rfl

theorem matching_source_is_audited :
    execute 9 report { input with specification := some (specification "blue") } history =
      (.ok false, history ++ [⟨9, .ok false⟩]) := rfl

theorem successful_inspection_retains_both_values_and_callable :
    inspect report input = .ok ⟨"label", "green", "blue"⟩ := rfl

theorem unknown_specification_is_not_a_safe_result :
    execute 9 report { input with specification := none } history =
      (.error .unknownSpecification, history ++ [⟨9, .error .unknownSpecification⟩]) := rfl

theorem malformed_specification_is_not_a_default_value :
    execute 9 report { input with specification := some "" } history =
      (.error (.specification (.document .invalidDocument)),
       history ++ [⟨9, .error (.specification (.document .invalidDocument))⟩]) := rfl

theorem other_revision_specification_is_rejected :
    assess report { input with toScope := ⟨"typescript", "another", "label"⟩ } =
      .error (.specification (.document .wrongScope)) := rfl

theorem other_callable_specification_is_rejected :
    assess report { input with toScope := ⟨"typescript", "example", "other"⟩ } =
      .error (.specification (.document .wrongScope)) := rfl

theorem other_source_revision_is_rejected :
    assess { report with source_sha256 := "other" } input =
      .error (.implementation (.wrongRevision "other")) := rfl

theorem other_report_callable_is_rejected :
    assess { report with function := "other" } input =
      .error (.implementation (.wrongScope "typescript" "other")) := rfl

theorem a_partial_declaration_cannot_supply_behavior :
    assess { report with declaration := ⟨0, 8⟩ } input =
      .error (.implementation (.unsupportedDeclaration 0)) := rfl

theorem an_empty_declaration_is_a_retained_error :
    execute 9 { report with declaration := ⟨0, 0⟩ } input history =
      (.error (.implementation (.invalidDeclarationSpan 0 0)),
       history ++ [⟨9, .error (.implementation (.invalidDeclarationSpan 0 0))⟩]) := rfl

end CWE.ExpectedBehaviorExamples
