import Vulnology.CWE.DescriptorOperations

/-! Canonical descriptor replay over the existing process/file interpreters.
Fork-style copying and same-PID program-image invocation are separate actual
occurrences. This is a closed symbolic fragment, not host fork/exec execution.
No caller supplies slots, receipts, a machine, or an execution handler. -/
namespace CWE.DescriptorRuntime

def validateTable [DecidableEq Key] (failure : Failure) (table : Option (List (Key × Value))) :
    Except Failure Unit := do
  match table with
  | none => pure () -- Preserve unknown until an applicable operation requires it.
  | some rows => if !(rows.map Prod.fst).Nodup then throw failure

def policyProcess (processes : List Process) (reference : Nat) : Except Failure Unit := do
  match ProcessInformationRuntime.process processes reference with
  | .ok _ => pure ()
  | .error _ => throw .unknownPolicyProcess

def prepare (request : Request) : Except Failure Prepared := do
  let actual ← (ProcessInformationRuntime.prepare request.process).mapError Failure.process
  if actual.commands ≠ [] then throw .unsupportedProcessCommands
  if actual.machine.environment ≠ [] then throw .unsupportedEnvironment
  let store ← CheckedInput.require .unknownStore request.store
  if !(store.map FileInformationRuntime.Node.id).Nodup then throw (.file .duplicateNode)
  let context ← CheckedInput.require .unknownContext request.context
  let commands ← CheckedInput.require .unknownCommands request.commands
  validateTable .duplicateRoutes (some context.files.routes)
  validateTable .duplicateCapabilities (some context.files.capabilities)
  validateTable .duplicateWritable (some context.files.writable)
  validateTable .ambiguousWriteAuthority context.writeAuthority
  validateTable .ambiguousResource context.resources
  validateTable .ambiguousPhase context.phases
  validateTable .ambiguousAuthority context.authority
  match context.writeAuthority with
  | none => pure ()
  | some rows => for row in rows do policyProcess actual.machine.processes row.1.1
  match context.phases with
  | none => pure ()
  | some rows => for row in rows do policyProcess actual.machine.processes row.1.1
  match context.authority with
  | none => pure ()
  | some rows => for row in rows do policyProcess actual.machine.processes row.1.1
  match context.resources with
  | none => pure ()
  | some rows => for row in rows do
      let resolved ← fromFile (FileInformationRuntime.resolve context.files store row.1.path)
      if resolved.node.id ≠ row.1.node then throw .inconsistentResource
  let phases := actual.machine.processes.map fun process => (process.reference,Phase.initial)
  let machine : Machine := ⟨FileInformationRuntime.initial store,actual.machine,0,phases,
    [],[],[],[],[],[],[],[],commands,none,none,[]⟩
  pure ⟨actual.context,context,machine,commands⟩

def invokeProcess (context : ProcessInformationRuntime.ProcessContext) (target parent : Nat) :
    Action ProcessInformationRuntime.Invocation := do
  let machine ← get
  let index := machine.processes.invocations.length
  let before := machine.processes.invocations
  match ProcessInformationRuntime.perform context (.invoke target parent (some .all) [] []) machine.processes with
  | .error reason retained =>
      modify fun machine => {machine with processes := retained}
      throw (.process reason)
  | .ok _ retained =>
      modify fun machine => {machine with processes := retained}
      let actual ← ofExcept (CheckedInput.require .unexpectedInvocation retained.invocations[index]?)
      if retained.invocations.take index ≠ before || retained.invocations.drop index ≠ [actual] then
        throw .unexpectedInvocation
      let target ← ofExcept (process (← get) target)
      if actual.process ≠ target then throw .unexpectedInvocation
      pure actual

def recordInvocation (index : Nat) (nextPhase : Phase) (parent child : Process)
    (actual : ProcessInformationRuntime.Invocation) (slots : List Slot) (plans : List ExposurePlan) : Action Unit := do
  let machine ← get
  let invocation : ChildInvocation := ⟨index,nextPhase,parent,child,actual⟩
  let exposures := plans.map fun plan => Exposure.mk invocation plan.slot plan.opening plan.resource
    plan.resourceFacts plan.phaseFacts plan.authority
  let files ← ofExcept (retainLiveHandles machine.files slots machine.openings)
  modify fun machine => {machine with
    files := files
    slots := slots
    phases := machine.phases.map (fun entry => if entry.1 = child.reference then (entry.1,nextPhase) else entry)
    invocations := machine.invocations ++ [invocation]
    exposures := machine.exposures ++ exposures}

def forkChild (processContext : ProcessInformationRuntime.ProcessContext) (context : Context)
    (index parent child : Nat) : Action Unit := do
  let machine ← get
  let source ← ofExcept (process machine parent)
  let target ← ofExcept (process machine child)
  if source.operatingSystem ≠ target.operatingSystem then throw .crossSystemChild
  if source.pid = target.pid then throw .sameProcess
  let current ← ofExcept (phase machine target)
  if current ≠ .initial || machine.slots.any (fun slot => slot.owner.reference == child) then
    throw .childAlreadyActive
  let inherited := (machine.slots.filter fun slot => slot.owner.reference == parent && !slot.flags.closeOnFork).map
    fun slot => {slot with owner := target}
  for slot in inherited do
    if (child,slot.descriptor) ∈ machine.usedSlots then throw (.unsupportedInput .descriptorReuse)
  let plans ← ofExcept (inherited.mapM (planExposure context machine .forked))
  let actual ← invokeProcess processContext child parent
  recordInvocation index .forked source target actual (machine.slots ++ inherited) plans
  modify fun machine => {machine with usedSlots := machine.usedSlots ++
    (inherited.map fun slot => (child,slot.descriptor))}
  emit .forked

def execChild (processContext : ProcessInformationRuntime.ProcessContext) (context : Context)
    (index child : Nat) : Action Unit := do
  let machine ← get
  let target ← ofExcept (process machine child)
  let current ← ofExcept (phase machine target)
  if current = .executed then throw .unsupportedRepeatedExec
  let origin ← ofExcept (CheckedInput.lookupUnique .missingChildOrigin .ambiguousChildOrigin child
    ((machine.invocations.filter fun invocation => invocation.phase == .forked).map
      fun invocation => (invocation.child.reference,invocation)))
  let surviving := machine.slots.filter fun slot => slot.owner.reference == child && !slot.flags.closeOnExec
  let slots := machine.slots.filter (fun slot => slot.owner.reference != child) ++ surviving
  let plans ← ofExcept (surviving.mapM (planExposure context machine .executed))
  -- Existing .invoke targets the SAME child identity; the earlier actual fork
  -- receipt supplies its origin. A standing external relation supplies none.
  let actual ← invokeProcess processContext child child
  recordInvocation index .executed origin.parent target actual slots plans
  emit .executed

def dispatch (processContext : ProcessInformationRuntime.ProcessContext) (context : Context) (index : Nat) :
    Input → Action Unit
  | .open owner path descriptor mode flags => openDescriptor context index owner path descriptor mode flags
  | .close owner descriptor => closeDescriptor owner descriptor
  | .setFlags owner descriptor flags => setFlags owner descriptor flags
  | .forkChild parent child => forkChild processContext context index parent child
  | .execChild child => execChild processContext context index child
  | .read owner descriptor => readDescriptor owner descriptor
  | .write owner descriptor body => writeDescriptor owner descriptor body
  | .unsupported feature => throw (.unsupportedInput feature)

def fail (machine : Machine) (index : Nat) (reason : Failure) : Machine :=
  match machine.failure with
  | some _ => machine
  | none => {machine with
      failure := some reason
      failureAt := some index
      trace := machine.trace ++ [.failed reason]}

def runIndexed (processContext : ProcessInformationRuntime.ProcessContext) (context : Context) :
    List (Input × Nat) → Machine → Machine
  | [],machine => machine
  | (input,index) :: rest,machine =>
      match machine.failure with
      | some _ => machine
      | none =>
          let staged := {machine with
            pending := rest.map Prod.fst
            trace := machine.trace ++ [.started index input.kind]}
          match dispatch processContext context index input staged with
          | .error reason retained =>
              fail {retained with frames := retained.frames ++
                [⟨index,input,machine.version,retained.version,some reason⟩]} index reason
          | .ok _ retained =>
              runIndexed processContext context rest {retained with
                frames := retained.frames ++ [⟨index,input,machine.version,retained.version,none⟩]
                trace := retained.trace ++ [.completed index input.kind]}

def evaluate (request : Request) : Evaluation :=
  match prepare request with
  | .error reason => ⟨request,.error reason,some reason⟩
  | .ok prepared =>
      let actual := runIndexed prepared.process prepared.context prepared.commands.zipIdx prepared.machine
      ⟨request,.ok actual,actual.failure⟩
def summarize (actual : Evaluation) : Summary :=
  match actual.state with
  | .error reason => ⟨none,[.failed reason],some reason,none,none⟩
  | .ok machine => ⟨some machine.version,machine.trace,actual.error,machine.failureAt,some machine.pending.length⟩
def execute (request : Request) (history : List Audit) : Evaluation × List Audit :=
  AuditedEvaluation.record summarize request.occurrence (evaluate request) history

structure ActualRun where
  request : Request
  history : List Audit
  result : Evaluation × List Audit
  actual : execute request history = result
def capture (request : Request) (history : List Audit) : ActualRun :=
  ⟨request,history,execute request history,rfl⟩

end CWE.DescriptorRuntime
