namespace CWE

/-- Select one resource operation in its observation context. A suppressed
operation has no occurrence and therefore no position in the event order. -/
structure LockOperation (Resource Moment : Type) where
  resource : Resource
  moment : Option Moment

def LockOperation.atUse {R T : Type} (o : LockOperation R T) (claim : T → Prop) : Prop :=
  match o.moment with
  | some t => claim t
  | none => False

instance {R T : Type} (o : LockOperation R T) (claim : T → Prop) [DecidablePred claim] :
    Decidable (o.atUse claim) := by
  unfold LockOperation.atUse
  cases o.moment <;> infer_instance

end CWE
