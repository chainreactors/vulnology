namespace BehaviorDifference

variable {Scenario : Type u} {Outcome : Type v}

/-- A possible behavior was added or removed for the same scenario. Two
different executions allowed by both relations do not establish a change. -/
def At (before after : Scenario → Outcome → Prop) (scenario : Scenario) (outcome : Outcome) : Prop :=
  (before scenario outcome ∧ ¬ after scenario outcome) ∨
    (after scenario outcome ∧ ¬ before scenario outcome)

def Changed (before after : Scenario → Outcome → Prop) : Prop :=
  ∃ scenario outcome, At before after scenario outcome

theorem swap {before after : Scenario → Outcome → Prop} {scenario outcome}
    (different : At before after scenario outcome) : At after before scenario outcome := different.symm

theorem equivalent_relations_exclude_difference {before after : Scenario → Outcome → Prop}
    (same : ∀ scenario outcome, before scenario outcome ↔ after scenario outcome) :
    ¬ Changed before after := by
  rintro ⟨scenario, outcome, (⟨old, absent⟩ | ⟨new, absent⟩)⟩
  · exact absent ((same scenario outcome).mp old)
  · exact absent ((same scenario outcome).mpr new)

theorem singleton_change_iff (before after : Outcome) :
    Changed (fun (_ : Unit) outcome => outcome = before)
      (fun (_ : Unit) outcome => outcome = after) ↔ before ≠ after := by
  constructor
  · rintro different rfl
    exact equivalent_relations_exclude_difference (fun _ _ => Iff.rfl) different
  · intro different
    exact ⟨(), before, Or.inl ⟨rfl, different⟩⟩

end BehaviorDifference
