import Vulnology.CWE.HandlerControlPath
import Vulnology.CWE.ControlResumePath
import Vulnology.CWE.InteractionControlPath

namespace CWE.ControlFlow.Examples

/-- The only feasible continuation under the disabled guard is a permitted stop. -/
def guarded : ControlFlow.Model Unit Unit Unit Bool where
  inScope _ := True
  specified _ _ _ := True
  performs _ _ _ p := p = []
  conforms _ _ _ p := p = []

theorem guarded_permitted : ¬ InsufficientControlFlowManagement guarded () :=
  SpecifiedBehavior.conforming_performances_exclude_violation (fun _ _ _ _ reached => reached)

def assignment (selected : Option (Option Bool)) (required : Bool) : HandlerAssignment Unit Unit Bool where
  boundary := ⟨fun _ => True, fun _ => True, fun _ _ => True, fun _ _ => required = true⟩
  available _ _ := selected
  implemented _ _ := some true
  specified _ _ := True
  permits _ _ h := h = true

theorem optional_wrong_binding_behind_guard :
    WrongHandlerAt (assignment (some (some false)) false) () () ∧
    ¬ MissingHandler (assignment (some (some false)) false).toHandlerProvision () ∧
    ¬ InsufficientControlFlowManagement guarded () := by
  refine ⟨⟨trivial, trivial, trivial, false, rfl, by change false ≠ true; decide⟩, ?_, guarded_permitted⟩
  rintro ⟨_, _, _, required, _⟩
  cases required

theorem missing_binding_with_permitted_stop :
    MissingHandlerAt (assignment (some none) true).toHandlerProvision () () ∧
    ¬ DeploymentOfWrongHandler (assignment (some none) true) () ∧
    ¬ InsufficientControlFlowManagement guarded () := by
  refine ⟨⟨trivial, trivial, rfl, Or.inl rfl⟩, ?_, guarded_permitted⟩
  rintro ⟨_, _, _, _, _, selected, _⟩
  cases selected

theorem unknown_binding :
    ¬ DeploymentOfWrongHandler (assignment none true) () ∧
    ¬ MissingHandler (assignment none true).toHandlerProvision () := by
  constructor
  · rintro ⟨_, _, _, _, _, selected, _⟩
    cases selected
  · rintro ⟨_, _, _, _, absent | ⟨_, selected, _⟩⟩
    · cases absent
    · cases selected

def incoming : InteractionFrequency Unit Unit Unit :=
  ⟨fun _ _ => True, fun _ _ => some 1, fun _ => [(), ()], fun _ _ _ => true⟩

theorem excess_arrivals_permitted_stop : ImproperControlOfInteractionFrequency incoming () () ∧
    ¬ InsufficientControlFlowManagement guarded () :=
  ⟨⟨trivial, 1, rfl, by decide⟩, guarded_permitted⟩

/-- Both paths end at the approved continuation. Only one visits a forbidden intermediate site. -/
def detour : ControlFlow.Model Unit Unit Unit Bool where
  inScope _ := True
  specified _ _ _ := True
  performs _ _ _ p := p = [false, true]
  conforms _ _ _ p := p = [true]

def resume : ControlResume.Observation Unit Unit Bool := ⟨(), .completed, some true, (· = some true)⟩

theorem intermediate_detour_with_correct_resume :
    InsufficientControlFlowManagement detour () ∧ ¬ IncorrectControlFlowScoping resume.model () := by
  exact ⟨⟨trivial, (), (), [false, true], trivial, rfl, by change [false, true] ≠ [true]; decide⟩,
    fun wrong => (ControlResume.Observation.incorrect_iff _).mp wrong rfl⟩

end CWE.ControlFlow.Examples
