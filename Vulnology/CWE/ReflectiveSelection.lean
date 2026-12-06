import Vulnology.CWE.EffectiveChoice

namespace CWE.ReflectiveSelection

/-- Refusal is an observed lookup outcome. Absence of a lookup is represented
separately by the outer Option. Target can identify a class or a member. -/
inductive Outcome (Target : Type) where
  | refused
  | selected (target : Target)
  deriving DecidableEq, BEq

/-- One deployment and selection site. Vary only the input supplied by the
same actor. The authority judges the target for that particular use. -/
structure Model (Actor Input Target : Type) where
  external : Actor → Prop
  supplies : Actor → Input → Prop
  reflective : Input → Prop
  lookup : Input → Option (Outcome Target)
  permits : Input → Target → Option Bool

end CWE.ReflectiveSelection

namespace CWE

def ExternallyControlledSelectionOfClassesOrCode (m : ReflectiveSelection.Model A I T) (u : A)
    (other actual : I) (target : T) :=
  m.external u ∧ m.reflective actual ∧ EffectiveChoice.Changes (m.supplies u) m.lookup other actual ∧
  m.lookup actual = some (.selected target) ∧ m.permits actual target = some false

namespace ReflectiveSelection

structure Pair where
  external : Bool
  reflective : Bool
  comparison : Option (Outcome String)
  actual : Option (Outcome String)
  permitted : Option (List String)

def Pair.model (p : Pair) : Model Unit Bool String where
  external _ := p.external = true
  supplies _ _ := True
  reflective _ := p.reflective = true
  lookup second := if second then p.actual else p.comparison
  permits _ target := p.permitted.map (·.contains target)

def Pair.controlled (p : Pair) := p.model.external () ∧
  EffectiveChoice.Changes (p.model.supplies ()) p.model.lookup false true

theorem Pair.controlled_iff (p : Pair) : p.controlled ↔
    p.external = true ∧ p.comparison.isSome = true ∧ p.actual.isSome = true ∧ p.comparison ≠ p.actual := by
  cases p with
  | mk external reflective comparison actual permitted =>
    cases comparison <;> cases actual <;> simp [controlled,model,EffectiveChoice.Changes]

instance (p : Pair) : Decidable p.controlled := decidable_of_iff _ p.controlled_iff.symm

def Pair.weakness (p : Pair) := ∃ target, ExternallyControlledSelectionOfClassesOrCode p.model () false true target

def Pair.disallowed (p : Pair) : Bool :=
  match p.actual with
  | some (.selected target) => p.permitted.any fun permitted => !permitted.contains target
  | _ => false

theorem Pair.weakness_iff (p : Pair) : p.weakness ↔ p.controlled ∧ p.reflective = true ∧ p.disallowed = true := by
  cases found : p.actual with
  | none => simp [weakness,ExternallyControlledSelectionOfClassesOrCode,model,disallowed,found]
  | some out =>
    cases out <;> cases policy : p.permitted <;> simp [policy,weakness,ExternallyControlledSelectionOfClassesOrCode,controlled,model,disallowed,found,and_assoc,and_left_comm,and_comm]

instance (p : Pair) : Decidable p.weakness := decidable_of_iff _ p.weakness_iff.symm

/-- Consequences bind the invocation, actual successor and its independent
flow contract to the selected code identity. Selection alone creates no edge. -/
structure Execution (Target Point : Type) where
  invokes : Target → Prop
  reaches : Target → Point → Prop
  expected : Target → Point → Prop

def Execution.unintended (e : Execution T P) (target : T) :=
  e.invokes target ∧ ∃ point, e.reaches target point ∧ ¬ e.expected target point

theorem Execution.uninvoked {e : Execution T P} {t} (idle : ¬ e.invokes t) : ¬ e.unintended t :=
  fun h => idle h.1

/-- The trace covers the complete selected invocation. A missed checkpoint
also needs an independent obligation to traverse it on this path. -/
def Execution.missedCheckpoint (e : Execution T (List P)) (required : T → P → Prop) (t : T) (check : P) :=
  required t check ∧ e.invokes t ∧ ∃ path, e.reaches t path ∧ check ∉ path

theorem Execution.checked_paths {e : Execution T (List P)} {t check} (required : T → P → Prop)
    (visited : ∀ path, e.reaches t path → check ∈ path) : ¬ e.missedCheckpoint required t check := by
  rintro ⟨_,_,path,observed,absent⟩
  exact absent (visited path observed)

end ReflectiveSelection
end CWE
