namespace GenerationCell

structure Slot where
  generation : Nat
  value : Nat
  deriving DecidableEq

structure Ticket where
  address : Nat
  generation : Nat
  deriving DecidableEq

inductive Failure where
  | unmapped (address : Nat)
  | stale (ticket : Ticket) (currentGeneration : Nat)
  deriving DecidableEq

def replace (old : Slot) (value : Nat) : Slot := ⟨old.generation + 1, value⟩

def load (cells : List Slot) (ticket : Ticket) : Except Failure Nat :=
  match cells[ticket.address]? with
  | none => .error (.unmapped ticket.address)
  | some slot => .ok slot.value

def readWith {m : Type → Type} [Monad m] (loadValue : Ticket → m (Except Failure Nat))
    (checked : Bool) (ticket : Ticket) (cells : List Slot) : m (Except Failure Nat) :=
  if checked then
    match cells[ticket.address]? with
    | none => pure (.error (.unmapped ticket.address))
    | some slot => if slot.generation = ticket.generation then loadValue ticket else pure (.error (.stale ticket slot.generation))
  else loadValue ticket

def read (checked : Bool) (ticket : Ticket) (cells : List Slot) : Except Failure Nat :=
  Id.run (readWith (pure ∘ load cells) checked ticket cells)

end GenerationCell
