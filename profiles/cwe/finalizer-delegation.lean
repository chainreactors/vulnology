namespace CWE

/-- One included declaration and its complete inventory of calls that use the
super receiver and resolve to the parent finalizer. -/
structure FinalizerDelegation (Site : Type) where
  finalizer : Bool
  parentCalls : List Site

def FinalizerWithoutSuperFinalize (d : FinalizerDelegation Site) : Prop :=
  d.finalizer = true ∧ d.parentCalls = []

instance (d : FinalizerDelegation Site) : Decidable (FinalizerWithoutSuperFinalize d) :=
  decidable_of_iff (d.finalizer = true ∧ d.parentCalls.isEmpty = true) (by
    simp [FinalizerWithoutSuperFinalize])

end CWE
