/-! Executable direct-Lean descriptor facade. Operations reuse the actual
process/file runtime; this source owns dispatch, finite replay and audit wiring.
It supplies no machine, process identity, authority or invocation receipt. -/
namespace SourceDescriptor
open CWE CWE.DescriptorRuntime

def prepare (request : Request) : Except Failure Prepared :=
  DescriptorRuntime.prepare request

def openDescriptor (context : DescriptorRuntime.Context) (index owner : Nat) (path : Path) (descriptor : Nat)
    (mode : Option Mode) (flags : Option Flags) : Action Unit :=
  DescriptorRuntime.openDescriptor context index owner path descriptor mode flags

def closeDescriptor (owner descriptor : Nat) : Action Unit :=
  DescriptorRuntime.closeDescriptor owner descriptor

def setFlags (owner descriptor : Nat) (flags : Option Flags) : Action Unit :=
  DescriptorRuntime.setFlags owner descriptor flags

def forkChild (processContext : ProcessInformationRuntime.ProcessContext) (context : DescriptorRuntime.Context)
    (index parent child : Nat) : Action Unit :=
  DescriptorRuntime.forkChild processContext context index parent child

def execChild (processContext : ProcessInformationRuntime.ProcessContext) (context : DescriptorRuntime.Context)
    (index child : Nat) : Action Unit :=
  DescriptorRuntime.execChild processContext context index child

def readDescriptor (owner descriptor : Nat) : Action Unit := do
  let machine ← get
  let (slot,original,_) ← ofExcept (resolveSlot machine owner descriptor)
  if !slot.mode.allows .read then throw .descriptorModeDenied
  let resource := original.resource
  let artifact := FileInformationRuntime.artifact resource.snapshot ⟨resource.path,resource.node⟩
  modify fun machine => {machine with readings := machine.readings ++ [⟨slot.owner,slot,original,resource,artifact⟩]}
  emit .read

def writeDescriptor (owner descriptor : Nat) (body : FileInformationRuntime.Body) : Action Unit :=
  DescriptorRuntime.writeDescriptor owner descriptor body

def dispatch (processContext : ProcessInformationRuntime.ProcessContext) (context : DescriptorRuntime.Context) (index : Nat) :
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

def runIndexed (processContext : ProcessInformationRuntime.ProcessContext) (context : DescriptorRuntime.Context) :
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

def checkedAuthority (machine : Machine) : Except Failure AuthorityTable :=
  DescriptorRuntime.checkedAuthority machine

def admit (execution : ActualRun) : Except AdmissionFailure AdmittedRun :=
  execution.admit

end SourceDescriptor
