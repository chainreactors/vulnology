namespace SourceResourceClearingClearBeforeCopy

open CWE CWE.ResourceClearingRuntime

def perform (program : Program) (policy : Policy) : Command → Action Unit
  | .acquire handle actor address extent headWords => do
      let actor ← ofExcept (CheckedInput.require .unknownActor actor)
      let state ← get
      if state.handles.any (fun entry => entry.1 == handle) then throw .duplicateHandle
      let layout ← match TypedResourceProtocol.layout heapEnvironment extent with
        | .ok layout => pure layout | .error reason => throw (.heap reason)
      if layout.cells < headWords.length then throw .oversizedPrefix
      let previous ← backing policy address layout.cells
      let words := headWords ++ previous.drop headWords.length
      let _ ← ofExcept (validate policy actor words)
      if program.deny then throw .denied
      let pointer ← allocate actor address extent words
      modify fun state => {state with handles := state.handles ++ [(handle,pointer)]}
  | .alias source target => do
      let pointer ← held source
      let state ← get
      if state.handles.any (fun entry => entry.1 == target) then throw .duplicateHandle
      modify fun state => {state with handles := state.handles ++ [(target,pointer)]}
      emit (.aliased source target)
  | .clear handle => do clear program.clear policy handle (← held handle)
  | .release handle => do release policy (← held handle) true
  | .resize handle address extent => do
      let original ← held handle
      let resource ← resolve original
      let actor ← owner original
      let layout ← match TypedResourceProtocol.layout heapEnvironment extent with
        | .ok layout => pure layout | .error reason => throw (.heap reason)
      let _ ← ofExcept (validate policy actor resource.words)
      let pool ← ofExcept (CheckedInput.require .unknownPool policy.pool)
      let _ ← ofExcept (validate policy pool resource.words)
      if program.resize = .inPlaceRealloc ∧ address ≠ original.address then throw .inconsistentInPlace
      let previous ← if program.resize = .inPlaceRealloc then do
          if layout.cells ≤ resource.words.length then pure (resource.words.take layout.cells)
          else
            let value ← ofExcept (CheckedInput.require .unknownFreshMemory policy.freshMemory)
            pure (resource.words ++ List.replicate (layout.cells-resource.words.length) value)
        else backing policy address layout.cells
      let _ ← ofExcept (validate policy actor previous)
      if program.deny then throw .denied
      if program.resize = .movingRealloc ∨ program.resize = .inPlaceRealloc then
        let state ← get
        emit (.realloc ⟨state.trace.length,snapshot actor resource,address,extent⟩)
      if program.resize = .clearThenCopy ∨ program.resize = .manual then clear program.clear policy handle original
      let source ← resolve original
      let words := source.words.take layout.cells ++ previous.drop source.words.length
      let replacement ← if program.resize = .inPlaceRealloc then do
          release policy original false
          allocate actor address extent words
        else allocate actor address extent words
      if program.resize = .manual then clear program.clear policy handle original
      if program.resize ≠ .inPlaceRealloc then release policy original true
      setHandle handle replacement
      emit (.resized original replacement program.resize)
  | .read handle index => do
      let pointer ← held handle
      let actor ← owner pointer
      let resource ← resolve pointer
      let _ ← ofExcept (validate policy actor resource.words)
      let state ← get
      let actual := TypedResourceProtocol.access heapEnvironment state.heap ⟨pointer,.field index⟩
      set {state with heap := actual.1}
      match actual.2 with
      | .accessed execution => match execution.outcome with
          | .value value => emit (.read (snapshot actor execution.resource) index value)
          | .undefined => throw (.heap .inconsistentOutcome)
      | .error reason => throw (.heap reason)
      | _ => throw .inconsistentHeapResult

def dispatch (program : Program) (policy : Policy) (state : CWE.ResourceClearingRuntime.State) (command : Command) : CWE.ResourceClearingRuntime.State × Option Failure :=
  match perform program policy command state.toMachine with
  | .ok _ actual => (⟨actual,state.errors⟩,none)
  | .error reason retained => (failure ⟨retained,state.errors⟩ reason,some reason)

def drive (program : Program) (policy : Policy) (state : CWE.ResourceClearingRuntime.State)
    (commands : List Command) : CWE.ResourceClearingRuntime.State × Option Failure :=
  driveWith (dispatch program policy) state commands

def evaluate (program : Program) (request : Request) : Evaluation :=
  match CheckedInput.require Failure.unknownPolicy request.policy,
      CheckedInput.require Failure.unknownCommands request.commands with
  | .error reason, _ | _, .error reason => ⟨failure initial reason,some reason⟩
  | .ok policy, .ok commands =>
      let actual := drive program policy initial commands
      ⟨actual.1,actual.2⟩

def execute (operation : Request → Evaluation) (request : Request) (history : List Audit) :
    Evaluation × List Audit :=
  let actual := operation request
  (actual,history ++ [⟨request.occurrence,actual⟩])

end SourceResourceClearingClearBeforeCopy
