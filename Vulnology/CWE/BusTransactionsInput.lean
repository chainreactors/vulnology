import Vulnology.Theories.CheckedInput

namespace CWE.BusTransactionsInput

abbrev BusKey := Nat × (Nat × Nat)
structure Key where
  snapshot : Nat
  bus : Nat
  transaction : Nat
  incarnation : Nat
  deriving DecidableEq

inductive Kind where | read | write deriving DecidableEq
inductive CheckStatus where | pending | passed | denied deriving DecidableEq
def CheckStatus.complete : CheckStatus → Bool
  | .pending => false
  | .passed | .denied => true

inductive ManagerOp where
  | tick (cycles : Nat) | supply (data : Nat) | finish | release | stall
  deriving DecidableEq

inductive Operation where
  | manager (operation : ManagerOp)
  | check (accepted : Bool)
  deriving DecidableEq

structure Topology where
  hardware : Bool
  onChip : Bool
  sharedBus : Bool
  managers : List Nat
  deriving DecidableEq

structure Contract where
  manager : Nat
  kind : Kind
  destination : Nat
  required : Option Bool
  budget : Option Nat
  continuation : Option (List Operation)
  deriving DecidableEq

structure Environment where
  topologies : Option (List (BusKey × Option Topology))
  transactions : Option (List (Key × Option Contract))

structure Request where
  occurrence : Nat
  key : Key
  manager : Nat
  deriving DecidableEq

inductive Failure where
  | unknownTopologies | missingTopology | ambiguousTopology | unknownTopology
  | missingManager (manager : Nat) | ambiguousManager (manager : Nat)
  | unknownTransactions | missingTransaction | ambiguousTransaction | unknownTransaction | managerMismatch
  | unknownCheckRequirement | unknownBudget | unknownContinuation | unknownCheckStatus | unknownData
  | busBusy | unboundedContinuation | securityRejected | duplicateCheck | managerStalled
  | duplicateData | dataAfterCompletion | completionWithoutData | repeatedCompletion
  | releaseBeforeCompletion | repeatedRelease | incompleteProtocol | abortedBeforePropagation | downstreamFailed
  deriving DecidableEq

def checkManagers (managers : List Nat) : List Nat → Except Failure Unit
  | [] => .ok ()
  | manager :: rest => do
    let _ ← CheckedInput.lookupUnique (.missingManager manager) (.ambiguousManager manager)
      manager (managers.map fun value => (value, ()))
    checkManagers managers rest

structure Known where
  key : Key
  topology : Topology
  manager : Nat
  kind : Kind
  destination : Nat
  required : Bool
  budget : Nat
  continuation : List Operation
  check : CheckStatus
  data : Option Nat
  deriving DecidableEq

def Known.speculativeScope (known : Known) : Bool :=
  decide (2 ≤ known.topology.managers.length) && known.topology.sharedBus && known.topology.onChip &&
    (known.kind == .write) && known.data.isNone

def admit (environment : Environment) (check : Option CheckStatus) (data : Option (Option Nat))
    (request : Request) : Except Failure Known := do
  let topologies ← CheckedInput.require .unknownTopologies environment.topologies
  let observed ← CheckedInput.lookupUnique .missingTopology .ambiguousTopology
    (request.key.snapshot, request.key.bus, request.key.incarnation) topologies
  let topology ← CheckedInput.require .unknownTopology observed
  checkManagers topology.managers topology.managers
  let _ ← CheckedInput.lookupUnique (.missingManager request.manager) (.ambiguousManager request.manager)
    request.manager (topology.managers.map fun manager => (manager, ()))
  let transactions ← CheckedInput.require .unknownTransactions environment.transactions
  let observed ← CheckedInput.lookupUnique .missingTransaction .ambiguousTransaction request.key transactions
  let contract ← CheckedInput.require .unknownTransaction observed
  if contract.manager ≠ request.manager then throw .managerMismatch
  let required ← CheckedInput.require .unknownCheckRequirement contract.required
  let budget ← CheckedInput.require .unknownBudget contract.budget
  let continuation ← CheckedInput.require .unknownContinuation contract.continuation
  let status ← CheckedInput.require .unknownCheckStatus check
  let payload ← CheckedInput.require .unknownData data
  pure ⟨request.key, topology, request.manager, contract.kind, contract.destination,
    required, budget, continuation, status, payload⟩

end CWE.BusTransactionsInput
