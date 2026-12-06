import Vulnology.CWE.FileAccessRuntime
import Vulnology.CWE.ProcessInformationRuntime

/-! The descriptor facet owns no process identities or filesystem. Its slots
refer to actual FileInformationRuntime opens; resources carry the existing
FileAccessRuntime version and entire store snapshot. All receipts are private.
Only canonical replay, never an injected machine/handler, supplies models. -/
namespace CWE.DescriptorRuntime

abbrev Process := ProcessInformationRuntime.Process
abbrev Path := FileInformationRuntime.Path
abbrev Handle := FileInformationRuntime.Handle
abbrev Resource := FileAccessRuntime.Resource

inductive IoOperation where | read | write deriving DecidableEq, BEq
inductive Mode where | read | write | readWrite deriving DecidableEq
def Mode.allows : Mode → IoOperation → Bool
  | .read,.read | .write,.write | .readWrite,_ => true
  | _,_ => false
structure Flags where
  closeOnFork : Bool
  closeOnExec : Bool
  deriving DecidableEq
inductive Phase where | initial | forked | executed deriving DecidableEq, BEq
structure ResourceKey where
  path : Path
  node : Nat
  deriving DecidableEq, BEq
structure ResourceFacts where
  productOnly : Bool
  sensitive : Bool
  deriving DecidableEq
structure PhaseFacts where
  productMember : Bool
  untrusted : Bool
  deriving DecidableEq
structure Context where
  files : FileInformationRuntime.Policy
  writeAuthority : Option (List ((Nat × Path) × Bool))
  resources : Option (List (ResourceKey × ResourceFacts))
  phases : Option (List ((Nat × Phase) × PhaseFacts))
  authority : Option (List ((Nat × Phase × ResourceKey × IoOperation) × Bool))
  deriving DecidableEq

inductive Unsupported where
  | unlink | recreate | descriptorReuse | duplicate | socket | pipe | terminal
  deriving DecidableEq
inductive Input where
  | open (owner : Nat) (path : Path) (descriptor : Nat) (mode : Option Mode) (flags : Option Flags)
  | close (owner descriptor : Nat)
  | setFlags (owner descriptor : Nat) (flags : Option Flags)
  | forkChild (parent child : Nat)
  | execChild (child : Nat)
  | read (owner descriptor : Nat)
  | write (owner descriptor : Nat) (body : FileInformationRuntime.Body)
  | unsupported (feature : Unsupported)
  deriving DecidableEq
inductive InputKind where | open | close | flags | fork | exec | read | write | unsupported
  deriving DecidableEq
def Input.kind : Input → InputKind
  | .open .. => .open | .close .. => .close | .setFlags .. => .flags
  | .forkChild .. => .fork | .execChild .. => .exec | .read .. => .read
  | .write .. => .write | .unsupported .. => .unsupported

inductive Failure where
  | process (reason : ProcessInformationRuntime.Failure)
  | file (reason : FileInformationRuntime.Failure)
  | unknownStore | unknownContext | unknownCommands | unknownMode | unknownFlags
  | unknownResources | unknownResource | ambiguousResource | inconsistentResource
  | unknownPhases | unknownPhase | ambiguousPhase | unknownPolicyProcess
  | unknownAuthority | missingAuthority | ambiguousAuthority | contradictoryAuthority | inconsistentPrivateAuthority
  | unknownWriteAuthority | missingWriteAuthority | ambiguousWriteAuthority | writeDenied
  | duplicateRoutes | duplicateCapabilities | duplicateWritable
  | unknownSlot | duplicateSlot | missingOrigin | inconsistentOrigin | missingPhase
  | childAlreadyActive | sameProcess | crossSystemChild | missingChildOrigin | ambiguousChildOrigin
  | unsupportedRepeatedExec | unsupportedStandardDescriptor | unsupportedInput (feature : Unsupported)
  | unsupportedProcessCommands | unsupportedEnvironment | descriptorModeDenied | notFile
  | unexpectedInvocation
  deriving DecidableEq

structure Opening where
  command : Nat
  owner : Process
  descriptor : Nat
  handle : Handle
  resource : Resource
  mode : Mode
  flags : Flags
  deriving DecidableEq
structure Slot where
  owner : Process
  descriptor : Nat
  opening : Nat
  mode : Mode
  flags : Flags
  deriving DecidableEq
structure ChildInvocation where
  command : Nat
  phase : Phase
  parent : Process
  child : Process
  actual : ProcessInformationRuntime.Invocation
  deriving DecidableEq
structure Exposure where
  invocation : ChildInvocation
  slot : Slot
  opening : Opening
  resource : Resource
  resourceFacts : ResourceFacts
  phaseFacts : PhaseFacts
  authority : List (IoOperation × Bool)
  deriving DecidableEq
structure Reading where
  owner : Process
  slot : Slot
  opening : Opening
  resource : Resource
  artifact : FileInformationRuntime.Artifact
  deriving DecidableEq
structure Writing where
  owner : Process
  slot : Slot
  opening : Opening
  before : Resource
  after : Resource
  body : FileInformationRuntime.Body
  deriving DecidableEq
structure Frame where
  index : Nat
  input : Input
  beforeVersion : Nat
  afterVersion : Nat
  error : Option Failure
  deriving DecidableEq
inductive Event where
  | started (index : Nat) (kind : InputKind) | completed (index : Nat) (kind : InputKind)
  | opened | closed | flagsChanged | forked | executed | read | written
  | failed (reason : Failure)
  deriving DecidableEq
structure Machine where
  files : FileInformationRuntime.State
  processes : ProcessInformationRuntime.Machine
  version : Nat
  phases : List (Nat × Phase)
  slots : List Slot
  usedSlots : List (Nat × Nat)
  openings : List Opening
  invocations : List ChildInvocation
  exposures : List Exposure
  readings : List Reading
  writings : List Writing
  frames : List Frame
  pending : List Input
  failureAt : Option Nat
  failure : Option Failure
  trace : List Event
  deriving DecidableEq
abbrev Action := EStateM Failure Machine
structure Request where
  occurrence : Nat
  process : ProcessInformationRuntime.Request
  store : Option FileInformationRuntime.Store
  context : Option Context
  commands : Option (List Input)
  deriving DecidableEq
structure Prepared where
  process : ProcessInformationRuntime.ProcessContext
  context : Context
  machine : Machine
  commands : List Input
  deriving DecidableEq
structure Evaluation where
  request : Request
  state : Except Failure Machine
  error : Option Failure
structure Summary where
  version : Option Nat
  trace : List Event
  error : Option Failure
  failureAt : Option Nat
  pending : Option Nat
  deriving DecidableEq
abbrev Audit := AuditedEvaluation.Audit Summary

end CWE.DescriptorRuntime
