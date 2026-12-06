import Vulnology.CWE.PointerResultProtocol

namespace CWE.PointerResultExamples

open PointerResultProtocol

def environment : Environment :=
  ⟨fun allocation => if allocation = 1 ∨ allocation = 2 then some 20 else none,
    ⟨1, 4, 4, false⟩⟩

def request : Request := ⟨11, some 4⟩
def history : List Audit := [⟨1, .null⟩]
def endAllowed : Environment :=
  { environment with expected := { environment.expected with allowEnd := true } }

theorem outside_subbuffer : PointerReturnOutsideExpectedRange (model .uncheckedIndex environment request) () := by
  refine ⟨trivial, ⟨1, 8⟩, rfl, ?_⟩
  change ¬ Expected environment.expected _
  decide

theorem before_subbuffer :
    PointerReturnOutsideExpectedRange (model .uncheckedIndex environment ⟨12, some (-1)⟩) () := by
  refine ⟨trivial, ⟨1, 3⟩, rfl, ?_⟩
  change ¬ Expected environment.expected _
  decide

theorem wrong_allocation :
    PointerReturnOutsideExpectedRange (model (.fixed ⟨2, 5⟩) environment ⟨13, none⟩) () := by
  refine ⟨trivial, ⟨2, 5⟩, rfl, ?_⟩
  change ¬ Expected environment.expected _
  decide

theorem all_valid_indices_return (occurrence index) (lower : 0 ≤ index) (upper : index < 4) :
    run .checked (some environment) ⟨occurrence, some index⟩ = .pointer ⟨1, 4 + index⟩ := by
  apply checked_pointer_available environment ⟨occurrence, some index⟩ index 20 rfl rfl rfl
  · change 0 ≤ 4 + index
    omega
  · change 4 + index ≤ 20
    omega
  · dsimp only [Expected, BufferPositionRange.Permitted, environment]
    refine ⟨rfl, Or.inl ?_⟩
    unfold BufferPositionValid
    constructor <;> omega

theorem unchecked_really_returns_memory_position :
    run .uncheckedIndex (some environment) request = .pointer ⟨1, 8⟩ ∧
      run .checked (some environment) request = .error .outsideExpectedBuffer := ⟨rfl, rfl⟩

theorem approved_end_sentinel_available :
    run .checked (some endAllowed) request = .pointer ⟨1, 8⟩ ∧
      ¬ PointerReturnOutsideExpectedRange (model .checked endAllowed request) () :=
  ⟨rfl, checked_no_466 _ _⟩

theorem allocation_one_past_available :
    run .checked (some { environment with expected := ⟨1, 16, 4, true⟩ }) request =
      .pointer ⟨1, 20⟩ := rfl

theorem empty_without_sentinel_rejects :
    run .checked (some { environment with expected := ⟨1, 4, 0, false⟩ }) ⟨14, some 0⟩ =
      .error .outsideExpectedBuffer := rfl

theorem empty_with_sentinel_available :
    run .checked (some { environment with expected := ⟨1, 4, 0, true⟩ }) ⟨14, some 0⟩ =
      .pointer ⟨1, 4⟩ := rfl

theorem null_not_466 (environment request) :
    ¬ PointerReturnOutsideExpectedRange (model .null environment request) () := by
  rintro ⟨_, pointer, actual, _⟩
  cases actual

theorem number_not_466 (value environment request) :
    ¬ PointerReturnOutsideExpectedRange (model (.constant value) environment request) () := by
  rintro ⟨_, pointer, actual, _⟩
  cases actual

theorem invalid_formation_not_returned :
    run .uncheckedIndex (some environment) ⟨15, some (-5)⟩ = .error .outsideAllocation := rfl

theorem unknown_environment_audited (request history) :
    execute (run .checked) none request history =
      (.error .unknownEnvironment, history ++ [⟨request.occurrence, .error .unknownEnvironment⟩]) := rfl

theorem missing_index_audited :
    execute (run .checked) (some environment) ⟨16, none⟩ history =
      (.error .missingIndex, history ++ [⟨16, .error .missingIndex⟩]) := rfl

theorem missing_expected_allocation_audited :
    execute (run .checked) (some ⟨fun _ => none, environment.expected⟩) request history =
      (.error .invalidExpectedAllocation, history ++ [⟨11, .error .invalidExpectedAllocation⟩]) := rfl

theorem invalid_expected_range_audited :
    execute (run .checked) (some { environment with expected := ⟨1, -1, 4, false⟩ }) request history =
      (.error .invalidExpectedRange, history ++ [⟨11, .error .invalidExpectedRange⟩]) := rfl

theorem missing_return_allocation_audited :
    execute (run (.fixed ⟨3, 5⟩)) (some environment) request history =
      (.error .invalidReturnAllocation, history ++ [⟨11, .error .invalidReturnAllocation⟩]) := rfl

end CWE.PointerResultExamples
