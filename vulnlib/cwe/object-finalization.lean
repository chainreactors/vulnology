namespace CWE

/-- One complete method activation, including implicit calls made on its behalf.
Objects identify lifetime instances. The selected index is an actual access,
and only an invocation strictly later in this activation can discharge it. -/
inductive ObjectAction (Object Routine : Type) where
  | access (receiver : Object)
  | invoke (receiver : Object) (method : Routine)
  | other
  deriving DecidableEq

structure ObjectFinalization (Object Routine : Type) where
  actions : List (ObjectAction Object Routine)
  associated : Object → List Routine

def ObjectFinalization.CalledAfter (h : ObjectFinalization O F) (o : O) (i : Nat) :=
  ∃ f ∈ h.associated o, ObjectAction.invoke o f ∈ h.actions.drop (i + 1)

def UseOfObjectWithoutInvokingDestructor (h : ObjectFinalization O F) (o : O) (i : Nat) : Prop :=
  h.actions[i]? = some (.access o) ∧ h.associated o ≠ [] ∧ ¬ h.CalledAfter o i

instance [DecidableEq O] [DecidableEq F] (h : ObjectFinalization O F) (o : O) (i : Nat) :
    Decidable (UseOfObjectWithoutInvokingDestructor h o i) := by
  unfold UseOfObjectWithoutInvokingDestructor ObjectFinalization.CalledAfter
  infer_instance

theorem ObjectFinalization.later_call_excludes {h : ObjectFinalization O F} {o : O} {i : Nat}
    (f : F) (associated : f ∈ h.associated o) (later : ObjectAction.invoke o f ∈ h.actions.drop (i+1)) :
    ¬ UseOfObjectWithoutInvokingDestructor h o i := fun bad => bad.2.2 ⟨f,associated,later⟩

end CWE
