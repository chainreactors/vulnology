namespace CWE

inductive LayoutDomain where
  | protocol | memory
  deriving DecidableEq

/-- The operation actually relies on a proposition about this particular
representation. The representation may admit several equally valid assumptions. -/
structure LayoutUse (Layout : Type) where
  domain : LayoutDomain
  actual : Layout
  assumes : Layout → Prop
  reliesOn : Prop

def RelianceOnDataMemoryLayout (u : LayoutUse L) : Prop :=
  u.reliesOn ∧ ¬ u.assumes u.actual

theorem LayoutUse.valid {u : LayoutUse L} (satisfies : u.assumes u.actual) :
    ¬ RelianceOnDataMemoryLayout u := fun bad => bad.2 satisfies

end CWE
