import Vulnology.CWE.InteractionWeaknesses
import Vulnology.CWE.ParserInteractionRuntime
import Vulnology.CWE.ParserDifferentialInterpretation

namespace CWE.ParserInteractionInterpretation

open ParserDifferentialInput ParserDifferentialRuntime ParserInteractionRuntime

/-- Independently supplied parser specifications; conformance is universally
quantified over inputs, not inferred from one successful parse. Scope and
authority of these specifications remain host obligations. -/
structure Contracts where
  left : Algorithm
  right : Algorithm
  deriving DecidableEq

def conforms (implementation specification : Algorithm) : Prop :=
  ∀ input, parse implementation input = parse specification input

def leftView (known : Known) := project known.field (parse known.left.algorithm known.input)
def rightView (known : Known) := project known.field (parse known.right.algorithm known.input)

/-- This protocol's approved integrated contract requires A's sent expectation
to equal B's state. It is separate from the two parser specifications. A host
must establish that this contract describes the selected integration. -/
def model (known : Known) (observation : Observation) (contracts : Contracts) :
    InterpretingInteraction Unit Key View (List Cell) View where
  inScope _ := observation.actual = some (receipts known)
  integrates _ left right := left = known.leftKey ∧ right = known.rightKey
  independentlyCorrect _ entity :=
    (entity = known.leftKey ∧ conforms known.left.algorithm contracts.left) ∨
    (entity = known.rightKey ∧ conforms known.right.algorithm contracts.right)
  produces _ _ _ behavior := action known observation = some behavior
  correct _ _ _ behavior := behavior = rightView known
  interprets _ entity input meaning := input = known.input ∧
    ((entity = known.leftKey ∧ meaning = leftView known) ∨
     (entity = known.rightKey ∧ meaning = rightView known))
  actsOnPerception _ left right input perceived actual behavior :=
    left = known.leftKey ∧ right = known.rightKey ∧ input = known.input ∧
    perceived = leftView known ∧ actual = rightView known ∧ behavior = perceived

def Conflict (known : Known) (observation : Observation) : Prop :=
  known.leftKey ≠ known.rightKey ∧ observation.actual = some (receipts known) ∧
    observation.dispatched = true ∧ leftView known ≠ rightView known

instance (known observation) : Decidable (Conflict known observation) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

theorem action_from_bound_receipts (known observation)
    (bound : observation.actual = some (receipts known)) :
    action known observation = if observation.dispatched then some (leftView known) else none := by
  simp [action, bound, receipts, leftView]

theorem conflict_iff (known observation contracts) :
    InterpretationConflict (model known observation contracts) () ↔ Conflict known observation := by
  constructor
  · rintro ⟨bound, left, right, input, perceived, actual, behavior, distinct, ⟨rfl, rfl⟩,
      _, _, different, produced, ⟨_, _, _, hp, ha, hb⟩, _⟩
    have gate : observation.dispatched = true := by
      change action known observation = some behavior at produced
      rw [action_from_bound_receipts known observation bound] at produced
      cases h : observation.dispatched <;> simp_all
    exact ⟨distinct, bound, gate, by simpa [hp, ha] using different⟩
  · rintro ⟨distinct, bound, gate, different⟩
    refine ⟨bound, known.leftKey, known.rightKey, known.input, leftView known, rightView known,
      leftView known, distinct, ⟨rfl, rfl⟩, ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩,
      ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩, different, ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, different⟩
    change action known observation = some (leftView known)
    rw [action_from_bound_receipts known observation bound, gate]
    rfl

theorem checked_execution_excludes_436 (environment input machine request known observation contracts)
    (completed : (evaluate .checked environment input machine request).2 = .completed known observation) :
    ¬ InterpretationConflict (model known observation contracts) () := by
  intro conflict
  rcases (conflict_iff _ _ _).mp conflict with ⟨_, _, dispatched, different⟩
  exact different (ParserDifferentialInterpretation.checked_evaluation_contains_difference
    _ _ _ _ _ _ completed dispatched)

theorem conforming_conflict_establishes_435 (known observation contracts)
    (left : conforms known.left.algorithm contracts.left)
    (right : conforms known.right.algorithm contracts.right)
    (conflict : Conflict known observation) :
    ImproperInteraction (model known observation contracts).toComponentInteraction () := by
  apply conflict_implies_435_of_independent_correctness (m := model known observation contracts)
  · rintro a b ⟨rfl, rfl⟩
    exact ⟨Or.inl ⟨rfl, left⟩, Or.inr ⟨rfl, right⟩⟩
  · exact (conflict_iff _ _ _).mpr conflict

theorem improper_iff (known observation contracts) :
    ImproperInteraction (model known observation contracts).toComponentInteraction () ↔
      Conflict known observation ∧ conforms known.left.algorithm contracts.left ∧
        conforms known.right.algorithm contracts.right := by
  constructor
  · rintro ⟨bound, left, right, behavior, distinct, ⟨rfl, rfl⟩, first, second, produced, incorrect⟩
    have gate : observation.dispatched = true := by
      change action known observation = some behavior at produced
      rw [action_from_bound_receipts known observation bound] at produced
      cases h : observation.dispatched <;> simp_all
    have chosen : behavior = leftView known := by
      change action known observation = some behavior at produced
      rw [action_from_bound_receipts known observation bound, gate] at produced
      exact (Option.some.inj produced).symm
    have different : leftView known ≠ rightView known := by
      simpa [model, chosen] using incorrect
    refine ⟨⟨distinct, bound, gate, different⟩, ?_, ?_⟩
    · rcases first with ⟨_, correct⟩ | ⟨same, _⟩
      · exact correct
      · exact False.elim (distinct same)
    · rcases second with ⟨same, _⟩ | ⟨_, correct⟩
      · exact False.elim (distinct same.symm)
      · exact correct
  · rintro ⟨conflict, left, right⟩
    exact conforming_conflict_establishes_435 _ _ _ left right conflict

end CWE.ParserInteractionInterpretation
