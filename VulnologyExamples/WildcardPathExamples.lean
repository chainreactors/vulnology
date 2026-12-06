import Vulnology.CWE.PathSpelling
import Vulnology.CWE.CWE56WildcardPath

/-! An explicit finite namespace with a multi-result expansion. The approved
expander, wildcard grammar and snapshot are host inputs, not a glob frontend. -/
namespace CWE.WildcardExamples

def literal (name : String) : List Nat :=
  if name = "records-secret" then [0]
  else if name = "records-public" then [1]
  else [2]

def expand (enabled : Bool) (name : String) : List Nat :=
  if enabled then
    if name = "records*" then [1, 0]
    else if name = "public*" then [1]
    else if name = "missing*" then []
    else literal name
  else literal name

def intended (target : Nat) : Prop := target ≠ 0
instance (target : Nat) : Decidable (intended target) := inferInstanceAs (Decidable (_ ≠ _))
def allIntended (targets : List Nat) : Prop := ∀ target ∈ targets, intended target

instance (targets : List Nat) : Decidable (allIntended targets) :=
  inferInstanceAs (Decidable (∀ target ∈ targets, target ≠ 0))

def spellingGate (name : String) : Bool := name != "records-secret"

def input (enabled : Bool) (gate : String → Bool) : PathSpellingInput String Nat where
  reference := {
    inScope := fun _ => True
    supplied := fun request name => name = request
    resolves := fun _ name target => target ∈ expand enabled name
    intended := fun _ => intended
    uses := fun _ _ _ => False }
  site := {
    inScope := fun _ => True
    received := fun _ => True
    mustValidate := fun _ => True
    check := fun name => some (gate name) }
  scopeBinding := fun _ => Iff.rfl
  source := id
  constructs := fun request original name => original = request ∧ name = request
  admitted := fun request name => name = request ∧ gate name = true
  admissionBinding := fun _ _ h => h.1
  applied := fun request fragment name target => enabled = true ∧ fragment.value = ['*'] ∧
    fragment.render = request ∧ name = request ∧ target ∈ expand enabled name ∧
      request.toList.contains '*' = true
  sourceBinding := fun _ _ _ _ h => h.2.2.1
  constructionBinding := fun _ _ _ _ h => ⟨rfl, h.2.2.2.1⟩
  resolutionBinding := fun _ _ _ _ h => h.2.2.2.2.1

abbrev vulnerable := input true spellingGate
abbrev guarded (enabled) := input enabled (fun name => decide (allIntended (expand enabled name)))

def asterisk : PathFragment := ⟨"records".toList, ['*'], []⟩

theorem wildcard_reaches_protected : WildcardPathInput vulnerable "records*" := by
  exact ⟨⟨trivial, trivial, trivial⟩, asterisk, "records*", 0, rfl,
    ⟨rfl, rfl, rfl, rfl, by decide, rfl⟩, ⟨rfl, rfl⟩, fun h => h rfl⟩

theorem expansion_is_not_single_target :
    vulnerable.reference.resolves "records*" "records*" 1 ∧
    vulnerable.reference.resolves "records*" "records*" 0 ∧ (1 : Nat) ≠ 0 := by
  exact ⟨by change 1 ∈ expand true "records*"; decide,
    by change 0 ∈ expand true "records*"; decide, by decide⟩

theorem protected_literal_is_denied : spellingGate "records-secret" = false := rfl

theorem raw_gate_is_incorrect : ImproperInputValidation vulnerable.validation "records*" := by
  refine ⟨⟨trivial, trivial, trivial⟩, ?_⟩
  intro correct
  have valid := Decision.accepted_implies_property correct rfl
  exact valid "records*" 0 ⟨rfl, rfl⟩ (by change 0 ∈ expand true "records*"; decide) rfl

def firstOnlyGate (enabled : Bool) (name : String) : Bool :=
  match expand enabled name with
  | [] => true
  | first :: _ => decide (intended first)

theorem first_result_check_is_insufficient :
    WildcardPathInput (input true (firstOnlyGate true)) "records*" := by
  exact ⟨⟨trivial, trivial, trivial⟩, asterisk, "records*", 0, rfl,
    ⟨rfl, rfl, rfl, rfl, by decide, rfl⟩, ⟨rfl, rfl⟩, fun h => h rfl⟩

theorem first_result_can_be_safe : firstOnlyGate true "records*" = true ∧
    ¬ allIntended (expand true "records*") := by
  refine ⟨rfl, ?_⟩
  intro valid
  exact valid 0 (by decide) rfl

theorem literal_asterisk_is_not_wildcard (name) :
    ¬ WildcardPathInput (input false spellingGate) name := by
  rintro ⟨_, _, _, _, _, applied, _⟩
  cases applied.1

theorem harmless_public_expansion : ¬ WildcardPathInput vulnerable "public*" := by
  rintro ⟨_, _, name, target, _, applied, _, outside⟩
  have same : name = "public*" := applied.2.2.2.1
  have member : target ∈ expand true name := applied.2.2.2.2.1
  rw [same] at member
  have equal : target = 1 := by simpa [expand] using member
  apply outside
  change target ≠ 0
  rw [equal]
  decide

theorem required_property_iff {enabled gate request} :
    (input enabled gate).validation.property request ↔ allIntended (expand enabled request) := by
  constructor
  · intro valid target member
    exact valid request target ⟨rfl, rfl⟩ member
  · rintro valid name target ⟨_, rfl⟩ member
    exact valid target member

theorem guarded_all_patterns_safe (enabled request) : ¬ WildcardPathInput (guarded enabled) request := by
  apply correctEnforcedValidation_excludes_pathSpellingFailure
  · refine ⟨decide (allIntended (expand enabled request)), rfl, ?_⟩
    exact decide_eq_true_iff.trans required_property_iff.symm
  · intro _ admitted
    have accepted := admitted.2
    rw [admitted.1] at accepted
    exact congrArg some accepted

def select (enabled : Bool) (name : String) : Option (List Nat) :=
  DataTransform.transformThenValidate (expand enabled) allIntended name

theorem select_returns_all_intended {enabled name targets} (delivered : select enabled name = some targets) :
    allIntended targets := DataTransform.transformThenValidate_returns_valid delivered

theorem mixed_expansion_rejected : select true "records*" = none := rfl
theorem public_expansion_allowed : select true "public*" = some [1] := rfl
theorem empty_expansion_allowed : select true "missing*" = some [] := rfl
theorem literal_asterisk_allowed : select false "records*" = some [2] := rfl

theorem source_is_original_pattern :
    ¬ vulnerable.applied "public*" asterisk "public*" 1 := by
  intro applied
  exact (by decide : asterisk.render ≠ "public*") applied.2.2.1

end CWE.WildcardExamples
