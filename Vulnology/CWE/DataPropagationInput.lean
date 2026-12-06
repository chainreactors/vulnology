import Vulnology.Theories.CheckedInput

/-! Receiver contracts and actual source fields are independent inputs.
The key binds snapshot, exact receiver and incarnation. Unknown observations
are outside the admitted model; an empty known source is a real absence.
Security relevance and need are distinct, host-approved rule fields. -/
namespace CWE.DataPropagationInput

inductive Receiver where
  | component (id : Nat)
  | function (id : Nat)
  | state (phase : Nat)
  deriving DecidableEq

abbrev Key := Nat × (Receiver × Nat)
abbrev Cell := Nat × Nat

structure Rule where
  expected : Nat
  needed : Bool
  critical : Bool
  deriving DecidableEq

structure Item where
  field : Nat
  rule : Rule
  deriving DecidableEq

def Item.cell (item : Item) : Cell := (item.field, item.rule.expected)

structure Request where
  occurrence : Nat
  snapshot : Nat
  receiver : Receiver
  incarnation : Nat
  deriving DecidableEq

structure Environment where
  contracts : Option (List (Key × Option (List (Nat × Option Rule))))

inductive Failure where
  | unknownContracts | missingContract | ambiguousContract | unknownRules
  | missingRule (field : Nat) | ambiguousRule (field : Nat) | unknownRule (field : Nat)
  | unknownSource | missingSourceField (field : Nat) | ambiguousSourceField (field : Nat)
  | incompleteSource (fields : List Nat)
  | abortedBeforeTransfer | receiverFailed
  deriving DecidableEq

def readRules (rows : List (Nat × Option Rule)) : List (Nat × Option Rule) → Except Failure (List Item)
  | [] => .ok []
  | (field, _) :: rest => do
    let observed ← CheckedInput.lookupUnique (.missingRule field) (.ambiguousRule field) field rows
    let rule ← CheckedInput.require (.unknownRule field) observed
    let tail ← readRules rows rest
    pure (⟨field, rule⟩ :: tail)

def checkSource (rows : List Cell) : List Cell → Except Failure Unit
  | [] => .ok ()
  | (field, _) :: rest => do
    let _ ← CheckedInput.lookupUnique (.missingSourceField field) (.ambiguousSourceField field) field rows
    checkSource rows rest

structure Known where
  key : Key
  requirements : List Item
  source : List Cell
  deriving DecidableEq

def Known.Complete (known : Known) (payload : List Cell) : Prop :=
  ∀ item ∈ known.requirements,
    item.rule.needed = true → item.rule.critical = true → item.cell ∈ payload

instance (known : Known) (payload : List Cell) : Decidable (known.Complete payload) :=
  inferInstanceAs (Decidable (∀ item ∈ known.requirements,
    item.rule.needed = true → item.rule.critical = true → item.cell ∈ payload))

def Known.missingFields (known : Known) (payload : List Cell) : List Nat :=
  (known.requirements.filter fun item =>
    item.rule.needed && item.rule.critical && !payload.contains item.cell).map Item.field

def admit (environment : Environment) (source : Option (List Cell)) (request : Request) : Except Failure Known := do
  let contracts ← CheckedInput.require .unknownContracts environment.contracts
  let key := (request.snapshot, request.receiver, request.incarnation)
  let observed ← CheckedInput.lookupUnique .missingContract .ambiguousContract key contracts
  let rows ← CheckedInput.require .unknownRules observed
  let requirements ← readRules rows rows
  let values ← CheckedInput.require .unknownSource source
  checkSource values values
  pure ⟨key, requirements, values⟩

end CWE.DataPropagationInput
