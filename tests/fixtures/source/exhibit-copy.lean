/-! An in-memory exhibit store keeps a new copy in a private draft slot.
The store owns the slot. Callers receive only the result of the read operation.
The final policy is supplied when copying starts, and is applied at publication. -/
namespace ExhibitCopy

structure Policy where
  exhibit : Nat
  owner : Nat
  readers : List Nat
  deriving DecidableEq, Repr

structure Document where
  policy : Policy
  items : List Nat
  deriving DecidableEq, Repr

structure Draft where
  destination : Policy
  remaining : List Nat
  copiedReverse : List Nat
  deriving DecidableEq, Repr

inductive Slot where
  | copying (draft : Draft)
  | published (doc : Document)
  deriving DecidableEq, Repr

inductive Failure where
  | privateDraft | denied | missingPolicy | otherOwner | sameDestination
  | alreadyPublished | noRemainingItems | incomplete
  deriving DecidableEq, Repr

def read (actor : Nat) : Slot → Except Failure (List Nat)
  | .copying _ => .error .privateDraft
  | .published doc =>
    if actor = doc.policy.owner ∨ actor ∈ doc.policy.readers then .ok doc.items else .error .denied

def beginCopy (actor : Nat) (source : Document) (policy : Option Policy) : Except Failure Slot := do
  let items ← read actor (.published source)
  let dest ← CheckedInput.require .missingPolicy policy
  if dest.owner ≠ actor then throw .otherOwner
  if dest.exhibit = source.policy.exhibit then throw .sameDestination
  return .copying ⟨dest, items, []⟩

/-- Each call processes exactly one item and retains the same destination. -/
def copyOne (actor : Nat) : Slot → Except Failure Slot
  | .published _ => .error .alreadyPublished
  | .copying d =>
    if actor ≠ d.destination.owner then .error .otherOwner else
    match d.remaining with
    | [] => .error .noRemainingItems
    | x :: xs => .ok (.copying {d with remaining := xs, copiedReverse := x :: d.copiedReverse})

def publish (actor : Nat) : Slot → Except Failure Slot
  | .published _ => .error .alreadyPublished
  | .copying d =>
    if actor ≠ d.destination.owner then .error .otherOwner else
    if d.remaining.isEmpty then .ok (.published ⟨d.destination, d.copiedReverse.reverse⟩) else .error .incomplete

def original : Document := ⟨⟨3, 1, [4]⟩, [5, 8]⟩
def approved : Policy := ⟨9, 4, [7]⟩

end ExhibitCopy
