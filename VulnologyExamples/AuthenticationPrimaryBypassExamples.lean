import Vulnology.CWE.AuthenticationPrimaryBypassModel
import Vulnology.CWE.AuthenticationPrimaryBypassProtocol
import VulnologyExamples.AuthenticationExecutionExamples

namespace CWE.AuthenticationPrimaryBypassExamples

open AuthenticationProtocol AuthenticationEntryProtocol AuthenticationPrimaryBypassProtocol

abbrev algorithm : AuthenticationAlgorithm Unit Attempt (Option Bool) where
  inScope := fun _ => True
  required := fun _ => True
  inputAllowed := fun _ _ => True
  reference := fun _ attempt => AuthenticationProtocol.repaired attempt.request
  implementation := fun _ attempt => AuthenticationProtocol.repaired attempt.request

abbrev mechanism (run : Attempt → CopyState → Result) (actual : CopyState) :
    PrimaryAuthenticationMechanism Unit Attempt Nat (Option Credential) Nat CopyState Cause Result where
  algorithm := algorithm
  execution := (AuthenticationExecutionExamples.execution (fun attempt => (run attempt actual).authentication)).onOccurrences Prod.snd
  state := fun _ _ => actual
  run := fun _ => run
  evaluated := Result.evaluated
  outcome := Result.authentication
  admits := fun result => admission result = .ok true
  primary := primary
  repair := repair
  preserves := preserves
  actualCheck := fun _ _ => rfl

theorem algorithm_sound (run actual) : (mechanism run actual).SoundAlgorithm () := by
  intro attempt _
  change Decision.Sound (valid attempt.request) (AuthenticationProtocol.repaired attempt.request)
  exact Decision.correct_implies_sound (Decision.correct_decide (valid attempt.request))

theorem implemented_calls_faithful (actual) : (mechanism implemented actual).FaithfulCalls () :=
  fun _ _ _ => ⟨trivial, rfl⟩

theorem repaired_calls_faithful (actual) : (mechanism repaired actual).FaithfulCalls () :=
  fun _ _ _ => ⟨trivial, rfl⟩

theorem skipped_calls_faithful (actual) : (mechanism skipAfterOverflow actual).FaithfulCalls () := by
  intro attempt state _
  by_cases overflow : (!state.checked && decide (state.capacity < state.payload.length)) = true
  · simp [mechanism, algorithm, skipAfterOverflow, overflow, execute, AuthenticationOutcome.gated]
  · simp [mechanism, algorithm, skipAfterOverflow, overflow, execute, AuthenticationOutcome.gated]

theorem algorithm_is_not_303 : ¬ IncorrectAuthenticationAlgorithm algorithm () :=
  algorithmRefinement_excludes_incorrectAuthenticationAlgorithm (fun _ _ => rfl)

abbrev overflow : CopyState := ⟨1, [0, 1], false⟩
abbrev anonymous : Attempt :=
  ⟨{ AuthenticationExamples.noEvidence with claim := none }, 9, [], true⟩

abbrev forged : Attempt := AuthenticationExecutionExamples.forged

theorem anonymous_admitted_by_adjacent_write : admission (implemented anonymous overflow) = .ok true := rfl

theorem anonymous_algorithm_rejected : (implemented anonymous overflow).authentication.check = some false := rfl

theorem anonymous_does_not_establish_identity : (implemented anonymous overflow).authentication.established = none := rfl

theorem restored_primary_has_explicit_bounds_error :
    (implemented anonymous (repair .copyBoundary overflow)).copied = .error (.bounds 2 1) := rfl

theorem anonymous_primary_bypass : AuthenticationBypassByPrimaryWeakness (mechanism implemented overflow) () := by
  refine ⟨trivial, trivial, algorithm_sound _ _, implemented_calls_faithful _,
    anonymous, .copyBoundary, trivial, ⟨trivial, trivial, Or.inl rfl⟩, rfl,
    ⟨rfl, Or.inl rfl⟩, ?_, ⟨rfl, by decide⟩, ?_, ⟨rfl, rfl⟩, rfl, ?_⟩
  · change ¬ valid anonymous.request
    decide
  · rintro ⟨impossible, _⟩
    cases impossible
  · intro impossible
    cases impossible

theorem verifier_skip_from_primary_is_305 :
    AuthenticationBypassByPrimaryWeakness (mechanism skipAfterOverflow overflow) () := by
  refine ⟨trivial, trivial, algorithm_sound _ _, skipped_calls_faithful _,
    anonymous, .copyBoundary, trivial, ⟨trivial, trivial, Or.inl rfl⟩, rfl,
    ⟨rfl, Or.inl rfl⟩, ?_, ⟨rfl, by decide⟩, ?_, ⟨rfl, rfl⟩, rfl, ?_⟩
  · change ¬ valid anonymous.request
    decide
  · rintro ⟨impossible, _⟩
    cases impossible
  · intro impossible
    cases impossible

theorem skipped_verifier_is_recorded :
    (skipAfterOverflow anonymous overflow).evaluated = none ∧
      (skipAfterOverflow anonymous overflow).authentication.check = none := ⟨rfl, rfl⟩

theorem anonymous_bypass_is_not_spoofing :
    ¬ AuthenticationSpoofing (mechanism implemented overflow).execution ((), anonymous) := by
  rintro ⟨_, _, _, impossible, _⟩
  cases impossible

theorem sound_rejection_can_coexist_with_primary_bypass :
    (mechanism implemented overflow).execution.authentication.CheckSufficient ((), anonymous) :=
  Decision.rejected_is_sound _

theorem repaired_admission_supported (attempt : Attempt) (state : CopyState)
    (admitted : admission (repaired attempt state) = .ok true) : valid attempt.request :=
  Decision.sound_accepted_implies_property (algorithm_sound repaired state attempt trivial)
    (repaired_admission_requires_check attempt state admitted)

theorem repaired_rejects_unsupported (attempt : Attempt) (state : CopyState)
    (unsupported : ¬ valid attempt.request) : admission (repaired attempt state) ≠ .ok true :=
  fun admitted => unsupported (repaired_admission_supported attempt state admitted)

theorem repaired_excludes_primary_bypass (state : CopyState) :
    ¬ AuthenticationBypassByPrimaryWeakness (mechanism repaired state) () := by
  apply enforcedAuthentication_excludes_primaryWeaknessBypass
  intro attempt _ admitted
  exact repaired_admission_supported attempt state admitted

theorem checked_state_has_no_primary (state : CopyState) :
    ¬ AuthenticationBypassByPrimaryWeakness (mechanism implemented { state with checked := true }) () := by
  apply noSeparatePrimaryWeakness_excludes_authenticationBypass
  intro _ _ primary
  exact Bool.noConfusion primary.1

theorem ineffective_primary_repair_not_305 :
    ¬ AuthenticationBypassByPrimaryWeakness { mechanism implemented overflow with repair := fun _ state => state } () :=
  unchangedMechanismAfterPrimaryRepair_excludes_authenticationBypass (fun _ _ => rfl)

theorem unrelated_repair_not_305 :
    ¬ AuthenticationBypassByPrimaryWeakness { mechanism implemented overflow with preserves := fun _ _ _ => False } () := by
  rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, impossible, _⟩
  exact impossible

/-- A primary defect and an admission can co-occur without causality: if the
mechanism ignores the repaired state, repairing this defect changes nothing. -/
theorem cooccurrence_without_causality_not_305 :
    ¬ AuthenticationBypassByPrimaryWeakness
      (mechanism (fun attempt _ => implemented attempt overflow) overflow) () :=
  unchangedMechanismAfterPrimaryRepair_excludes_authenticationBypass (fun _ _ => rfl)

theorem out_of_scope_not_305 (run state) :
    ¬ AuthenticationBypassByPrimaryWeakness
      { mechanism run state with algorithm := { algorithm with inScope := fun _ => False } } () := fun h => h.1

theorem authentication_not_required_not_305 (run state) :
    ¬ AuthenticationBypassByPrimaryWeakness
      { mechanism run state with algorithm := { algorithm with required := fun _ => False } } () := fun h => h.2.1

theorem unreachable_not_305 (run state) :
    ¬ AuthenticationBypassByPrimaryWeakness
      { mechanism run state with execution := { (mechanism run state).execution with feasible := fun _ => False } } () := by
  rintro ⟨_, _, _, _, _, _, _, _, impossible, _⟩
  exact impossible

theorem unavailable_material_not_305 (run state) :
    ¬ AuthenticationBypassByPrimaryWeakness
      { mechanism run state with execution := { (mechanism run state).execution with canPresent := fun _ _ _ => False } } () := by
  rintro ⟨_, _, _, _, _, _, _, _, _, impossible, _⟩
  exact impossible

abbrev weakAlgorithm : AuthenticationAlgorithm Unit Attempt (Option Bool) :=
  { algorithm with implementation := fun _ attempt => AuthenticationProtocol.subjectOnly attempt.request }

theorem weak_algorithm_is_not_fully_sound (run state) :
    ¬ ({ mechanism run state with algorithm := weakAlgorithm }).SoundAlgorithm () := by
  intro sound
  have admitted := Decision.sound_accepted_implies_property (sound forged trivial) rfl
  have unsupported : ¬ valid forged.request := by decide
  exact unsupported admitted

theorem weak_algorithm_not_305 (run state) :
    ¬ AuthenticationBypassByPrimaryWeakness { mechanism run state with algorithm := weakAlgorithm } () :=
  fun h => weak_algorithm_is_not_fully_sound run state h.2.2.1

theorem weak_algorithm_is_sound_at_anonymous_request :
    Decision.Sound (valid anonymous.request) (AuthenticationProtocol.subjectOnly anonymous.request) :=
  Decision.rejected_is_sound _

theorem exact_capacity_is_not_overflow :
    admission (repaired ⟨AuthenticationExamples.authentic, 7, [], true⟩ ⟨2, [0, 1], false⟩) = .ok true := rfl

theorem write_beyond_allocation_has_explicit_error :
    admission (implemented anonymous ⟨1, [0, 1, 9], false⟩) = .error (.outsideAllocation 2 1) := rfl

theorem overflow_rejecting_value_not_305 :
    ¬ AuthenticationBypassByPrimaryWeakness (mechanism implemented ⟨1, [0, 0], false⟩) () := by
  apply enforcedAuthentication_excludes_primaryWeaknessBypass
  intro attempt _ admitted
  change (Except.ok false : Except CopyError Bool) = .ok true at admitted
  cases admitted

theorem beyond_allocation_error_not_305 :
    ¬ AuthenticationBypassByPrimaryWeakness (mechanism implemented ⟨1, [0, 1, 9], false⟩) () := by
  apply enforcedAuthentication_excludes_primaryWeaknessBypass
  intro attempt _ admitted
  change (Except.error (.outsideAllocation 2 1) : Except CopyError Bool) = .ok true at admitted
  cases admitted

end CWE.AuthenticationPrimaryBypassExamples
