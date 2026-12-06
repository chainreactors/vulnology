import Vulnology.Mod.StructuralConsistency
import Vulnology.CWE.ElementProtocol

/-! Reuse the independent element protocol. Structural records carry versions
that must agree as one complete group; unrelated atomic values are excluded.
Agreement policy is independent of component completeness. -/
namespace CWE.StructuralConsistencyExamples

open ElementProtocol

def participants (input : Input) : List Element := input.filter Element.structural

def Agrees (elements : List Element) : Prop :=
  ∀ left ∈ elements, ∀ right ∈ elements, left.value = right.value

def agrees (elements : List Element) : Bool :=
  elements.all fun left => elements.all fun right => decide (left.value = right.value)

def repaired (input : Input) : Option (List Nat) :=
  if agrees (participants input) then some (values input) else none

def model (handle : Input → Option (List Nat)) : StructuralConsistency Input Input (List Nat) Element where
  observed := {
    flow := {
      inScope := fun _ => True
      produced := fun input wire => wire = input
      interpret := fun wire outcome => outcome = handle wire
      acceptable := fun input meaning => Agrees (participants input) ∧ meaning = values input }
    received := fun _ => True
    intended := fun input outcome => outcome = none ∨ (outcome = some (values input) ∧ Agrees (participants input))
    observes := fun _ wire _ elements => elements = wire }
  structural := fun _ element => element.structural = true
  identity := Element.identity
  mustAgree := fun input group => group = participants input
  consistent := fun _ => Agrees

def raw (input : Input) : Option (List Nat) := some (values input)

def record (identity value : Nat) : Element := ⟨identity, true, [⟨1, 0⟩], 1, value⟩
def pair : Input := [record 0 7, record 1 8]
def thirdMismatch : Input := [record 0 7, record 1 7, record 2 8]
def correct : Input := [record 0 7, record 1 7]
def singleton : Input := [record 0 7]
def duplicateEvidence : Input := [record 0 7, record 0 8]
def unrelatedAtomic : Input := [record 0 7, ⟨1, false, [], 0, 99⟩]

theorem accepted_inconsistent {input : Input} {handle : Input → Option (List Nat)}
    (accepted : handle input = some (values input)) (distinct : ((participants input).map Element.identity).Nodup)
    (two : 2 ≤ (participants input).length) (different : ¬ Agrees (participants input)) :
    ImproperInconsistentStructuralElementHandling (model handle) input := by
  refine ⟨trivial, trivial, input, some (values input), input, rfl, accepted.symm, rfl,
    ⟨participants input, ?_, distinct, two, rfl, different⟩, ?_⟩
  · intro element member
    exact ⟨(List.mem_filter.mp member).1, (List.mem_filter.mp member).2⟩
  · rintro (impossible | ⟨_, agreed⟩)
    · cases impossible
    · exact different agreed

theorem inconsistent_pair : ImproperInconsistentStructuralElementHandling (model raw) pair := by
  apply accepted_inconsistent rfl <;> simp [participants, pair, record, Agrees]

theorem third_element_matters : ImproperInconsistentStructuralElementHandling (model raw) thirdMismatch := by
  apply accepted_inconsistent rfl <;> simp [participants, thirdMismatch, record, Agrees]

theorem same_versions_safe : ¬ ImproperInconsistentStructuralElementHandling (model raw) correct := by
  apply correctHandling_excludes_handlingObservationFailure
  intro wire outcome produced interpreted
  subst wire
  subst outcome
  exact Or.inr ⟨rfl, by simp [Agrees, participants, correct, record]⟩

theorem one_element_insufficient : ¬ ImproperInconsistentStructuralElementHandling (model raw) singleton := by
  rintro ⟨_, _, _, _, _, _, _, _, ⟨group, _, _, two, required, _⟩, _⟩
  have actual : group = participants singleton := required
  subst group
  simp [participants, singleton, record] at two

theorem duplicate_identity_insufficient :
    ¬ ImproperInconsistentStructuralElementHandling (model raw) duplicateEvidence := by
  rintro ⟨_, _, _, _, _, _, _, _, ⟨group, _, distinct, _, required, _⟩, _⟩
  have actual : group = participants duplicateEvidence := required
  subst group
  simp [participants, duplicateEvidence, record, model] at distinct

theorem unrelated_atomic_not_participant :
    ¬ ImproperInconsistentStructuralElementHandling (model raw) unrelatedAtomic := by
  apply correctHandling_excludes_handlingObservationFailure
  intro wire outcome produced interpreted
  subst wire
  subst outcome
  exact Or.inr ⟨rfl, by simp [Agrees, participants, unrelatedAtomic, record]⟩

def notRequired : StructuralConsistency Input Input (List Nat) Element :=
  { model raw with mustAgree := fun _ _ => False }

theorem no_required_agreement (input : Input) : ¬ ImproperInconsistentStructuralElementHandling notRequired input := by
  rintro ⟨_, _, _, _, _, _, _, _, ⟨_, _, _, _, required, _⟩, _⟩
  exact required

def unobserved : StructuralConsistency Input Input (List Nat) Element :=
  { model raw with observed := { (model raw).observed with observes := fun _ _ _ _ => False } }

theorem no_observation : ¬ ImproperInconsistentStructuralElementHandling unobserved pair := by
  rintro ⟨_, _, _, _, _, _, _, impossible, _⟩
  cases impossible

theorem correct_rejection (input : Input) :
    ¬ ImproperInconsistentStructuralElementHandling (model (fun _ => none)) input := by
  apply correctHandling_excludes_handlingObservationFailure
  intro wire outcome _ interpreted
  exact Or.inl interpreted

theorem repaired_correct (input : Input) : (model repaired).observed.intended input (repaired input) := by
  unfold repaired
  split
  next all =>
    refine Or.inr ⟨rfl, ?_⟩
    simpa only [agrees, List.all_eq_true, decide_eq_true_eq] using all
  next => exact Or.inl rfl

theorem repaired_all_safe (input : Input) : ¬ ImproperInconsistentStructuralElementHandling (model repaired) input := by
  apply correctHandling_excludes_handlingObservationFailure
  intro wire outcome produced interpreted
  subst wire
  subst outcome
  exact repaired_correct input

theorem inconsistent_pair_violates_boundary : ImproperNeutralization (model raw).observed.flow pair := by
  apply inconsistentStructuralElementHandling_with_safety_binding_implies_improperNeutralization inconsistent_pair
  intro outcome safe
  cases outcome with
  | none => exact False.elim safe
  | some meaning =>
    exact Or.inr ⟨congrArg some safe.2, safe.1⟩

def firstTwo (input : Input) : Option (List Nat) :=
  match participants input with
  | first :: second :: _ => if first.value = second.value then some (values input) else none
  | _ => some (values input)

theorem first_two_misses_third : ImproperInconsistentStructuralElementHandling (model firstTwo) thirdMismatch := by
  apply accepted_inconsistent rfl <;> simp [participants, thirdMismatch, record, Agrees]

theorem partial_group_not_required :
    ¬ (model raw).mustAgree thirdMismatch [record 0 7, record 1 7] := by
  change ¬ [record 0 7, record 1 7] = participants thirdMismatch
  decide

end CWE.StructuralConsistencyExamples
