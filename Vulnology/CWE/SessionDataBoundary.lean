namespace CWE

inductive SessionDisposition where | provided | used
  deriving DecidableEq

/-- At one disposition, the product selects a particular element from one
session's state for another session. The boundary policy is independent of the
storage mechanism and of whether both sessions belong to the same principal. -/
structure SessionDataBoundary (Occurrence Session Data : Type) where
  separate : Occurrence → Session → Session → Data → SessionDisposition → Prop
  selected : Occurrence → Session → Session → Data → Prop
  completed : Occurrence → Session → Data → SessionDisposition → Prop

def ExposureOfDataElementToWrongSession (m : SessionDataBoundary O S D) (o : O) : Prop :=
  ∃ owner recipient data disposition, owner ≠ recipient ∧ m.separate o owner recipient data disposition ∧
    m.selected o owner recipient data ∧ m.completed o recipient data disposition

theorem SessionDataBoundary.same_session_excludes (m : SessionDataBoundary O S D) (o : O)
    (isolated : ∀ a b d, m.selected o a b d → a = b) : ¬ ExposureOfDataElementToWrongSession m o := by
  rintro ⟨a,b,d,_,distinct,_,selected,_⟩
  exact distinct (isolated a b d selected)

end CWE
