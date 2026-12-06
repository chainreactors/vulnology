import Vulnology.CWE.LockOperation

namespace CWE

/-- An executed access needs exclusive protection and none of its observed
locking arrangements meets the resource's contract for that complete access.
An arrangement can denote a single lock or a whole protocol. -/
def ImproperResourceLocking {R T L : Type} (o : LockOperation R T) (arrangements : List L)
    (exclusive : R → T → Prop) (correct : R → T → L → Prop) : Prop :=
  o.atUse fun t => exclusive o.resource t ∧ ¬ ∃ lock ∈ arrangements, correct o.resource t lock

instance {R T L : Type} [DecidableEq L] (o : LockOperation R T) (arrangements : List L)
    (exclusive : R → T → Prop) (correct : R → T → L → Prop)
    [∀ r, DecidablePred (exclusive r)] [∀ r t, DecidablePred (correct r t)] :
    Decidable (ImproperResourceLocking o arrangements exclusive correct) := by
  unfold ImproperResourceLocking
  infer_instance

end CWE
