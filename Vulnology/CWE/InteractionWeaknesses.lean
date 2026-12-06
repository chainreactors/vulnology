import Vulnology.CWE.ComponentInteraction

namespace CWE

variable {Context : Type u} {Entity : Type v} {Behavior : Type w}
  {Input : Type x} {State : Type y}

/-- CWE-435: independently conforming entities introduce incorrect integrated
behavior. Neither a resulting vulnerability nor an exploit is required. -/
def ImproperInteraction (m : ComponentInteraction Context Entity Behavior) (context : Context) : Prop :=
  m.inScope context ∧ ∃ left right behavior,
    left ≠ right ∧ m.integrates context left right ∧
    m.independentlyCorrect context left ∧ m.independentlyCorrect context right ∧
    m.produces context left right behavior ∧ ¬ m.correct context left right behavior

/-- CWE-436: A's different handling causes an incorrect action based on its
perception of B's state. Independent conformance is not an extra requirement. -/
def InterpretationConflict
    (m : InterpretingInteraction Context Entity Behavior Input State) (context : Context) : Prop :=
  m.inScope context ∧ ∃ left right input perceived actual behavior,
    left ≠ right ∧ m.integrates context left right ∧
    m.interprets context left input perceived ∧ m.interprets context right input actual ∧
    perceived ≠ actual ∧ m.produces context left right behavior ∧
    m.actsOnPerception context left right input perceived actual behavior ∧
    ¬ m.correct context left right behavior

theorem correct_integrations_exclude_435
    {m : ComponentInteraction Context Entity Behavior} {context}
    (safe : ∀ left right behavior, m.integrates context left right →
      m.produces context left right behavior → m.correct context left right behavior) :
    ¬ ImproperInteraction m context := by
  rintro ⟨_, left, right, behavior, _, integrated, _, _, produced, incorrect⟩
  exact incorrect (safe left right behavior integrated produced)

theorem no_independently_correct_pair_excludes_435
    {m : ComponentInteraction Context Entity Behavior} {context}
    (nonconforming : ∀ left right, m.integrates context left right →
      ¬ (m.independentlyCorrect context left ∧ m.independentlyCorrect context right)) :
    ¬ ImproperInteraction m context := by
  rintro ⟨_, left, right, _, _, integrated, first, second, _⟩
  exact nonconforming left right integrated ⟨first, second⟩

theorem no_perception_based_action_excludes_436
    {m : InterpretingInteraction Context Entity Behavior Input State} {context}
    (absent : ∀ left right input perceived actual behavior,
      ¬ m.actsOnPerception context left right input perceived actual behavior) :
    ¬ InterpretationConflict m context := by
  rintro ⟨_, left, right, input, perceived, actual, behavior, _, _, _, _, _, _, based, _⟩
  exact absent left right input perceived actual behavior based

theorem correct_integrations_exclude_436
    {m : InterpretingInteraction Context Entity Behavior Input State} {context}
    (safe : ∀ left right behavior, m.integrates context left right →
      m.produces context left right behavior → m.correct context left right behavior) :
    ¬ InterpretationConflict m context := by
  rintro ⟨_, left, right, _, _, _, behavior, _, integrated, _, _, _, produced, _, incorrect⟩
  exact incorrect (safe left right behavior integrated produced)

/-- The catalogue edge is not a proof. Independent correctness supplies the
missing premise before this specific interpretation witness proves 435. -/
theorem conflict_implies_435_of_independent_correctness
    {m : InterpretingInteraction Context Entity Behavior Input State} {context}
    (conforming : ∀ left right, m.integrates context left right →
      m.independentlyCorrect context left ∧ m.independentlyCorrect context right)
    (conflict : InterpretationConflict m context) :
    ImproperInteraction m.toComponentInteraction context := by
  rcases conflict with ⟨scope, left, right, _, _, _, behavior, distinct, integrated,
    _, _, _, produced, _, incorrect⟩
  exact ⟨scope, left, right, behavior, distinct, integrated,
    (conforming left right integrated).1, (conforming left right integrated).2, produced, incorrect⟩

end CWE
