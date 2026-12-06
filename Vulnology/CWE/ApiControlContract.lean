import Vulnology.Theories.Material

namespace CWE

/-- A documented error is an outcome. Unspecified and implementation-defined
behavior retain constraints; undefined behavior imposes none. -/
inductive APIBehavior where
  | defined | definedError | unspecified | implementationDefined | undefined
  deriving DecidableEq, Lean.FromJson

/-- One API and control parameter under one applicable edition and use context.
Other preconditions are held fixed. A guarantee describes the contract, including
behavior on invalid input, independently of a particular implementation's output. -/
structure APIControl (Value : Type) where
  designated : Option Value
  admissible : Value → Prop
  behavior : Value → APIBehavior

def UndefinedBehaviorForInputToAPI (c : APIControl V) : Prop :=
  ∃ v, c.designated = some v ∧ c.admissible v ∧
    (∃ other, c.admissible other ∧ other ≠ v) ∧
    ∀ other, c.admissible other → other ≠ v → c.behavior other = .undefined

/-- A release contract distinguishes the designated value from the entire
complement in the parameter's typed domain. Both classes must be inhabited. -/
def APIControl.twoClause [DecidableEq V] (selected : V) (control : Bool) (domain : V → Prop)
    (atValue otherwise : APIBehavior) : APIControl V where
  designated := if control then some selected else none
  admissible := domain
  behavior v := if v = selected then atValue else otherwise

theorem APIControl.twoClause_condition_iff [DecidableEq V] (v : V) (control : Bool)
    (domain : V → Prop) (atValue otherwise : APIBehavior) (valid : domain v)
    (alternative : ∃ x, domain x ∧ x ≠ v) :
    UndefinedBehaviorForInputToAPI (twoClause v control domain atValue otherwise) ↔
      control = true ∧ otherwise = .undefined := by
  cases control
  · simp [UndefinedBehaviorForInputToAPI, twoClause]
  · constructor
    · rintro ⟨w, selected, _, _, outside⟩
      have equal : v = w := by simpa [twoClause] using selected
      subst w
      obtain ⟨x, possible, diff⟩ := alternative
      exact ⟨rfl, by simpa [twoClause, diff] using outside x possible diff⟩
    · rintro ⟨_, behavior⟩
      exact ⟨v, rfl, valid, alternative, fun x _ diff => by simp [twoClause, diff, behavior]⟩

/-- One off-contract input with a documented outcome rules out the universal
condition, even if a different off-contract input has undefined behavior. -/
theorem APIControl.other_guarantee_excludes {c : APIControl V} {v other : V}
    (selected : c.designated = some v) (possible : c.admissible other)
    (different : other ≠ v) (guaranteed : c.behavior other ≠ .undefined) :
    ¬ UndefinedBehaviorForInputToAPI c := by
  rintro ⟨w, same, _, _, outside⟩
  have eq := Option.some.inj (same.symm.trans selected)
  subst w
  exact guaranteed (outside other possible different)

/-- The interface has this condition even when every invocation is guarded by a wrapper. -/
theorem APIControl.guarded_calls_can_satisfy (guard : Bool) :
    ∃ c : APIControl Bool, UndefinedBehaviorForInputToAPI c ∧ c.designated = some guard ∧
      c.behavior guard = .defined := by
  let c : APIControl Bool := ⟨some guard, fun _ => True, fun v => if v = guard then .defined else .undefined⟩
  refine ⟨c, ⟨guard, rfl, trivial, ⟨!guard, trivial, by cases guard <;> decide⟩, ?_⟩, rfl, ?_⟩
  · intro v _ h
    simp [c, h]
  · simp [c]

end CWE
