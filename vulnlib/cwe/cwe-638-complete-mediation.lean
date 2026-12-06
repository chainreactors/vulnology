namespace CWE

/-- Access and Check identify occurrences. The host fixes the protected
boundary and complete record of relevant checks. Each check belongs to one
access attempt and has a known position relative to that attempt's resource use. -/
structure Mediation (Access Check Actor Resource : Type) where
  actor : Access → Actor
  resource : Access → Resource
  requiresCheck : Access → Prop
  accessed : Access → Prop
  owner : Check → Access
  timely : Check → Prop
  performed : Check → Actor → Resource → Prop

def Mediation.covered (m : Mediation A C U R) (a : A) :=
  ∃ c, m.owner c = a ∧ m.timely c ∧ m.performed c (m.actor a) (m.resource a)

def Mediation.missed (m : Mediation A C U R) (a : A) :=
  m.requiresCheck a ∧ m.accessed a ∧ ¬ m.covered a

def NotUsingCompleteMediation (m : Mediation A C U R) := ∃ a, m.missed a

theorem completeMediation_iff (m : Mediation A C U R) :
    ¬ NotUsingCompleteMediation m ↔ ∀ a, m.requiresCheck a → m.accessed a → m.covered a := by
  classical
  simp [NotUsingCompleteMediation, Mediation.missed]

end CWE
