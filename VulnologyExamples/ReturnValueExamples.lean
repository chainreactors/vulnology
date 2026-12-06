import Vulnology.Mod.ReturnValueCheck

/-! An operational status protocol: -1 is failure, 0 is completion and 1 is a
legitimate retry status not anticipated by the old caller. Arbitrary integers
exercise the check, while only the approved interval is a legitimate return.
A call with no returned value is kept separate from an unchecked returned value. -/
namespace CWE.ReturnExamples

def unchecked (_ : Int) : Option Bool := none

def wrong (value : Int) : Option Bool := some (decide (value < -1))

def repaired (value : Int) : Option Bool := some (decide (value ≠ 0))

abbrev fromCheck (check : Int → Option Bool) : ReturnValueCheck (Option Int) Int where
  inScope := fun _ => True
  returned := id
  requiresCheck := fun _ _ => True
  exceptional := fun _ value => value ≠ 0
  check := fun _ value => check value

abbrev unexpected (check : Int → Option Bool) : UnexpectedReturn (Option Int) Int where
  returns := fromCheck check
  legitimate := fun _ value => -1 ≤ value ∧ value ≤ 1
  expected := fun _ value => value = -1 ∨ value = 0

theorem unchecked_success : UncheckedReturnValue (fromCheck unchecked) (some 0) :=
  ⟨trivial, 0, rfl, trivial, rfl⟩

theorem unchecked_failure : UncheckedReturnValue (fromCheck unchecked) (some (-1)) :=
  ⟨trivial, -1, rfl, trivial, rfl⟩

theorem comparison_misses_failure : IncorrectReturnValueCheck (fromCheck wrong) (some (-1)) :=
  ⟨trivial, -1, rfl, trivial, by decide, by decide⟩

theorem comparison_was_performed : ¬ UncheckedReturnValue (fromCheck wrong) (some (-1)) := by
  rintro ⟨_, value, returned, _, absent⟩
  have equal : -1 = value := Option.some.inj returned
  subst value
  cases absent

theorem missing_check_not_performed : ¬ IncorrectReturnValueCheck (fromCheck unchecked) (some (-1)) :=
  uncheckedReturn_excludes_incorrectReturnCheck unchecked_failure

theorem repaired_checks (call value) :
    Decision.Correct ((fromCheck repaired).exceptional call value) ((fromCheck repaired).check call value) :=
  Decision.correct_decide (value ≠ 0)

theorem repaired_excludes_return_defects (call) :
    ¬ UncheckedReturnValue (fromCheck repaired) call ∧
      ¬ IncorrectReturnValueCheck (fromCheck repaired) call :=
  correctReturnChecks_exclude_defects (fun value _ _ => repaired_checks call value)

theorem unexpected_retry : UnexpectedReturnValue (unexpected wrong) (some 1) :=
  ⟨trivial, 1, rfl, trivial, by decide, by decide, by decide⟩

theorem unchecked_retry : UnexpectedReturnValue (unexpected unchecked) (some 1) :=
  ⟨trivial, 1, rfl, trivial, by decide, by decide, by decide⟩

theorem repaired_excludes_unexpected (call) : ¬ UnexpectedReturnValue (unexpected repaired) call := by
  rintro ⟨_, value, _, _, _, notExpected, undetected⟩
  have nonzero : value ≠ 0 := fun zero => notExpected (Or.inr zero)
  exact undetected (by simp [unexpected, fromCheck, repaired, nonzero])

theorem invalid_not_unexpected : ¬ UnexpectedReturnValue (unexpected unchecked) (some 99) := by
  rintro ⟨_, value, returned, _, valid, _⟩
  have equal : 99 = value := Option.some.inj returned
  subst value
  have bound : (99 : Int) ≤ 1 := valid.2
  omega

theorem expected_failure_not_unexpected : ¬ UnexpectedReturnValue (unexpected unchecked) (some (-1)) := by
  rintro ⟨_, value, returned, _, _, notExpected, _⟩
  have equal : -1 = value := Option.some.inj returned
  subst value
  exact notExpected (Or.inl rfl)

theorem no_return_no_defect (check) :
    ¬ UncheckedReturnValue (fromCheck check) none ∧
      ¬ IncorrectReturnValueCheck (fromCheck check) none ∧
        ¬ UnexpectedReturnValue (unexpected check) none := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro ⟨_, _, impossible, _⟩ <;> cases impossible

abbrev noCheckRequired : ReturnValueCheck (Option Int) Int :=
  { fromCheck unchecked with requiresCheck := fun _ _ => False }

theorem pure_result_needs_no_error_check (call) : ¬ UncheckedReturnValue noCheckRequired call := by
  rintro ⟨_, _, _, impossible, _⟩
  exact impossible

abbrev outOfScope : ReturnValueCheck (Option Int) Int :=
  { fromCheck unchecked with inScope := fun _ => False }

theorem outside_scope_excluded (call) : ¬ UncheckedReturnValue outOfScope call :=
  fun h => h.1

theorem false_alarm_is_not_missed_error :
    ¬ IncorrectReturnValueCheck (fromCheck (fun _ => some true)) (some 0) := by
  rintro ⟨_, value, returned, _, exceptional, _⟩
  have equal : 0 = value := Option.some.inj returned
  subst value
  exact exceptional rfl

theorem successful_call_does_not_prove_check_correct :
    ¬ IncorrectReturnValueCheck (fromCheck wrong) (some 0) ∧
      IncorrectReturnValueCheck (fromCheck wrong) (some (-1)) := by
  refine ⟨?_, comparison_misses_failure⟩
  rintro ⟨_, value, returned, _, exceptional, _⟩
  have equal : 0 = value := Option.some.inj returned
  subst value
  exact exceptional rfl

def mixed (value : Int) : Option Bool := if value = 0 then none else wrong value

theorem different_calls_can_have_both_defects :
    UncheckedReturnValue (fromCheck mixed) (some 0) ∧
      IncorrectReturnValueCheck (fromCheck mixed) (some (-1)) :=
  ⟨⟨trivial, 0, rfl, trivial, rfl⟩, ⟨trivial, -1, rfl, trivial, by decide, by decide⟩⟩

end CWE.ReturnExamples
