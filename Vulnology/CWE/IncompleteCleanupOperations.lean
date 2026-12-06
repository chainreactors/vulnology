import Vulnology.CWE.ResourceClearingRuntime

namespace CWE.IncompleteCleanupOperations

abbrev Pointer := TypedResourceProtocol.Pointer
abbrev Action := ResourceClearingRuntime.Action

inductive Erasure where
  | full | prefix (cells : Nat)
  deriving DecidableEq

/-- The only resource admitted to overwrite is freshly resolved from the
current live lifetime. Source code never supplies a Resource record. -/
def erase (pointer : Pointer) (mode : Erasure) : Action Unit := do
  let state ← get
  let resource ← match TypedResourceProtocol.resolve state.heap pointer with
    | .ok resource => pure resource
    | .error reason => throw (.heap reason)
  let count := match mode with | .full => resource.words.length | .prefix count => count
  if resource.words.length < count then throw .oversizedClear
  ResourceClearingRuntime.overwrite resource count

/-- Actual typed access, without unrelated information-classification policy.
The existing heap records the access and all failed effects before propagation. -/
def read (pointer : Pointer) (index : Nat) : Action TypedResourceProtocol.AccessExecution := do
  let state ← get
  let actual := TypedResourceProtocol.access ResourceClearingRuntime.heapEnvironment state.heap ⟨pointer,.field index⟩
  set { state with heap := actual.1 }
  match actual.2 with
  | .accessed execution => match execution.outcome with
    | .value _ => pure execution
    | .undefined => throw (.heap .inconsistentOutcome)
  | .error reason => throw (.heap reason)
  | _ => throw .inconsistentHeapResult

/-- Reuse real lifetime release and its own heap audit; no fabricated pool or
recipient is needed merely to establish cleanup. Residual words remain real. -/
def release (pointer : Pointer) : Action Unit := do
  let state ← get
  let actual := TypedResourceProtocol.release state.heap pointer
  set { state with heap := actual.1 }
  match actual.2 with
  | .released => pure ()
  | .error reason => throw (.heap reason)
  | _ => throw .inconsistentHeapResult

end CWE.IncompleteCleanupOperations
