/-! Correctness of a required Boolean decision, shared by independent domains.
`none` is an absent check; a performed rejection is `some false`. -/
namespace CWE.Decision

abbrev Agrees (property : Prop) (decision : Bool) : Prop :=
  decision = true ↔ property

abbrev Correct (property : Prop) (check : Option Bool) : Prop :=
  ∃ decision, check = some decision ∧ Agrees property decision

/-- A required check was performed and does not establish a false property.
Rejecting a valid input can be incomplete without being an unsafe acceptance. -/
abbrev Sound (property : Prop) (check : Option Bool) : Prop :=
  ∃ decision, check = some decision ∧ (decision = true → property)

theorem correct_implies_sound {property : Prop} {check : Option Bool}
    (correct : Correct property check) : Sound property check := by
  rcases correct with ⟨decision, present, agrees⟩
  exact ⟨decision, present, agrees.mp⟩

theorem rejected_is_sound (property : Prop) : Sound property (some false) :=
  ⟨false, rfl, fun impossible => Bool.noConfusion impossible⟩

theorem unsound_iff_absent_or_false_acceptance (property : Prop) (check : Option Bool) :
    ¬ Sound property check ↔ check = none ∨ (check = some true ∧ ¬ property) := by
  cases check with
  | none => simp [Sound]
  | some decision => cases decision <;> simp [Sound]

theorem sound_accepted_implies_property {property : Prop} {check : Option Bool}
    (sound : Sound property check) (accepted : check = some true) : property := by
  rcases sound with ⟨decision, present, establishes⟩
  exact establishes (Option.some.inj (present.symm.trans accepted))

theorem absent_not_correct (property : Prop) : ¬ Correct property none := by
  rintro ⟨decision, present, _⟩
  cases present

theorem correct_decide (property : Prop) [Decidable property] :
    Correct property (some (decide property)) :=
  ⟨decide property, rfl, decide_eq_true_iff⟩

theorem incorrect_iff_absent_or_wrong (property : Prop) (check : Option Bool) :
    ¬ Correct property check ↔ check = none ∨
      ∃ decision, check = some decision ∧ ¬ Agrees property decision := by
  constructor
  · intro incorrect
    cases present : check with
    | none => exact Or.inl rfl
    | some decision =>
      exact Or.inr ⟨decision, rfl, fun correct => incorrect ⟨decision, present, correct⟩⟩
  · rintro (absent | ⟨decision, present, wrong⟩)
    · rw [absent]
      exact absent_not_correct property
    · rintro ⟨other, same, correct⟩
      have equal := Option.some.inj (present.symm.trans same)
      exact wrong (equal ▸ correct)

theorem accepted_implies_property {property : Prop} {check : Option Bool}
    (correct : Correct property check) (accepted : check = some true) : property := by
  rcases correct with ⟨decision, present, agrees⟩
  have equal : decision = true := Option.some.inj (present.symm.trans accepted)
  exact agrees.mp equal

theorem rejected_implies_not_property {property : Prop} {check : Option Bool}
    (correct : Correct property check) (rejected : check = some false) : ¬ property := by
  rcases correct with ⟨decision, present, agrees⟩
  have equal : decision = false := Option.some.inj (present.symm.trans rejected)
  intro holds
  have impossible := agrees.mpr holds
  rw [equal] at impossible
  cases impossible

/-- A success check and a failure check carry the same information when the
performed Boolean is complemented. Absence remains absence. -/
theorem correct_complement_iff (property : Prop) (check : Option Bool) :
    Correct (¬ property) (check.map Bool.not) ↔ Correct property check := by
  classical
  cases check with
  | none => simp [Correct]
  | some decision => cases decision <;> simp [Correct, Agrees]

end CWE.Decision
