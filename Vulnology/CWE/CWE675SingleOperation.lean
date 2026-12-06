namespace CWE

/-- Actual invocations within one context, with its independently specified multiplicity.
An occurrence identifies one invocation, including when two calls execute concurrently. -/
structure OperationContext (Resource Operation Occurrence : Type) where
  onceOnly : Resource → Operation → Prop
  performs : Resource → Operation → Occurrence → Prop

abbrev MultipleOperationsInSingleOperationContext (c : OperationContext R O T)
    (resource : R) (op : O) (observed : T) : Prop :=
  c.onceOnly resource op ∧ c.performs resource op observed ∧
    ∃ other, other ≠ observed ∧ c.performs resource op other

theorem repeatable_excludes_singleOperationViolation {c : OperationContext R O T}
    {r : R} {op : O} {t : T} (repeatable : ¬ c.onceOnly r op) :
    ¬ MultipleOperationsInSingleOperationContext c r op t := fun h => repeatable h.1

end CWE
