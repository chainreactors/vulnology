namespace CWE

/-- One observation fixes the actual display, reader, viewing conditions and task.
The comparison glyph may be a familiar reference outside the current screen. -/
structure HomoglyphDisplay (Observation Glyph Meaning : Type) where
  presented : Observation → Glyph → Prop
  reference : Observation → Glyph → Prop
  denotes : Observation → Glyph → Meaning
  resembles : Observation → Glyph → Glyph → Prop
  distinguishesEasily : Observation → Glyph → Glyph → Prop
  mayReadAs : Observation → Glyph → Glyph → Prop

variable {O G M A : Type}

def InsufficientVisualDistinctionOfHomoglyphs (m : HomoglyphDisplay O G M) (o : O) (actual reference : G) : Prop :=
  m.presented o actual ∧ m.reference o reference ∧ actual ≠ reference ∧
    m.denotes o actual ≠ m.denotes o reference ∧ m.resembles o actual reference ∧
    ¬ m.distinguishesEasily o actual reference ∧ m.mayReadAs o actual reference

namespace HomoglyphDisplay

theorem effective_cue {m : HomoglyphDisplay O G M} {o a b} (cue : m.distinguishesEasily o a b) :
    ¬ InsufficientVisualDistinctionOfHomoglyphs m o a b := fun h => h.2.2.2.2.2.1 cue

theorem no_confusion {m : HomoglyphDisplay O G M} {o a b} (clear : ¬ m.mayReadAs o a b) :
    ¬ InsufficientVisualDistinctionOfHomoglyphs m o a b := fun h => clear h.2.2.2.2.2.2

/-- A decision made under the mistaken reading may select an unintended, insecure
destination. No completed action is a premise. -/
theorem possible_unintended_selection {m : HomoglyphDisplay O G M} {o a b}
    (choose : M → A) (allowed : A → Prop)
    (weak : InsufficientVisualDistinctionOfHomoglyphs m o a b)
    (intended : allowed (choose (m.denotes o a))) (other : ¬ allowed (choose (m.denotes o b))) :
    ∃ g, m.mayReadAs o a g ∧ choose (m.denotes o g) ≠ choose (m.denotes o a) ∧
      ¬ allowed (choose (m.denotes o g)) :=
  ⟨b, weak.2.2.2.2.2.2, fun eq => other (eq ▸ intended), other⟩

/-- An observer reviewing a record may overlook a distinct identity if its
lookalike would not warrant review; an actual missed review is unnecessary. -/
theorem possible_missed_record {m : HomoglyphDisplay O G M} {o a b} (requiresReview : M → Prop)
    (weak : InsufficientVisualDistinctionOfHomoglyphs m o a b)
    (actual : requiresReview (m.denotes o a)) (familiar : ¬ requiresReview (m.denotes o b)) :
    requiresReview (m.denotes o a) ∧ ∃ g, m.mayReadAs o a g ∧ ¬ requiresReview (m.denotes o g) :=
  ⟨actual, b, weak.2.2.2.2.2.2, familiar⟩

end HomoglyphDisplay
end CWE
