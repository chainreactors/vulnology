namespace CWE

/-- End positions describe the consumer's first effective null or equivalent
terminator. The host approves the applicable sequence and its allowed ends
independently of the output. A null appearing in unused capacity can lie
beyond the intended end. -/
structure SequenceTermination (Occurrence Sequence Position : Type) where
  mustTerminate : Occurrence → Prop
  produced : Occurrence → Sequence → Prop
  effectiveEnd : Sequence → Position → Prop
  allowedEnd : Occurrence → Position → Prop

/-- CWE-170. A produced string or array requiring null termination has no
effective terminator at an allowed position. -/
def ImproperNullTermination (m : SequenceTermination E S P) (e : E) : Prop :=
  m.mustTerminate e ∧ ∃ s, m.produced e s ∧ ¬ ∃ p, m.effectiveEnd s p ∧ m.allowedEnd e p

theorem proper_ends_exclude_improper_termination {m : SequenceTermination E S P} {e : E}
    (ends : ∀ s, m.produced e s → ∃ p, m.effectiveEnd s p ∧ m.allowedEnd e p) :
    ¬ ImproperNullTermination m e := by
  rintro ⟨_, s, produced, missing⟩
  exact missing (ends s produced)

end CWE
