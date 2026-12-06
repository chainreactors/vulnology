import Vulnology.CWE.DescriptorRuntime
import Vulnology.CWE.PrivateResourceModel

/-! Projection is sealed to canonical replay and an actual admitted machine.
An admission error has no fabricated empty model. After a later operation
failure, the admitted prefix remains evidence, not a claim of overall safety.
Historical exposure resources retain their exact receipt snapshot/version;
current reads/writes always resolve currentResource again. -/
namespace CWE.DescriptorRuntime

structure AuthorityKey where
  occurrence : Nat
  child : Process
  resource : Resource
  operation : IoOperation
  deriving DecidableEq
abbrev AuthorityTable := List (AuthorityKey × Bool)

def Exposure.authorityKey (exposure : Exposure) (operation : IoOperation) : AuthorityKey :=
  ⟨exposure.invocation.actual.occurrence,exposure.slot.owner,exposure.resource,operation⟩

/-- One ordered capability check. Disallowed modes do not consult metadata;
allowed modes keep every missing, duplicate and conflicting decision as an
error. Equal existing decisions retain the original table and its order. -/
def checkedAuthorityEntry (table : AuthorityTable) (exposure : Exposure)
    (operation : IoOperation) : Except Failure AuthorityTable := do
  if exposure.slot.mode.allows operation then
    let intended ← CheckedInput.lookupUnique .missingAuthority .ambiguousAuthority operation exposure.authority
    let key := exposure.authorityKey operation
    match table.filter (fun row => decide (row.1 = key)) with
    | [] => pure (table ++ [(key,intended)])
    | [(_,decision)] =>
        if decision ≠ intended then throw .contradictoryAuthority
        pure table
    | _ => throw .ambiguousAuthority
  else pure table

/-- Ordered seeded collection also specifies behavior for malformed seeds.
The public machine projection starts from the empty table. -/
def checkedAuthorityFrom (exposures : List Exposure) (operations : List IoOperation)
    (seed : AuthorityTable) : Except Failure AuthorityTable :=
  exposures.foldlM (fun table exposure =>
    operations.foldlM (fun table operation => checkedAuthorityEntry table exposure operation) table) seed

/-- Every actual capability has exactly one receipt decision. Repeated slots
may agree, but contradictory decisions are errors before a model exists. -/
def checkedAuthority (machine : Machine) : Except Failure AuthorityTable :=
  checkedAuthorityFrom machine.exposures [.read,.write] []

structure AdmittedRun where
  execution : ActualRun
  machine : Machine
  admitted : execution.result.1.state = .ok machine
  authority : AuthorityTable
  checked : checkedAuthority machine = .ok authority

/-- Rejected admission/projection retains the entire canonical execution and
an appended redacted diagnostic. A projection failure never supplies a model. -/
structure AdmissionFailure where
  execution : ActualRun
  reason : Failure
  history : List Audit
  recorded : history = execution.result.2 ++ [⟨execution.request.occurrence,
    {(summarize execution.result.1) with
      trace := (summarize execution.result.1).trace ++ [.failed reason]
      error := some reason}⟩]

def rejectAdmission (execution : ActualRun) (reason : Failure) : AdmissionFailure :=
  ⟨execution,reason,execution.result.2 ++ [⟨execution.request.occurrence,
    {(summarize execution.result.1) with
      trace := (summarize execution.result.1).trace ++ [.failed reason]
      error := some reason}⟩],rfl⟩

def ActualRun.admit (execution : ActualRun) : Except AdmissionFailure AdmittedRun :=
  match actual : execution.result.1.state with
  | .error reason => .error (rejectAdmission execution reason)
  | .ok machine =>
      match checked : checkedAuthority machine with
      | .error reason => .error (rejectAdmission execution reason)
      | .ok authority => .ok ⟨execution,machine,actual,authority,checked⟩

def exposureAt (run : AdmittedRun) (occurrence : Nat) (exposure : Exposure) : Prop :=
  exposure ∈ run.machine.exposures ∧ exposure.invocation.actual.occurrence = occurrence

def privateModel (run : AdmittedRun) : PrivateResourceAvailability Nat Process Resource where
  intendedOnlyProduct := fun occurrence resource => ∃ exposure,
    exposureAt run occurrence exposure ∧ exposure.resource = resource ∧ exposure.resourceFacts.productOnly = true
  untrusted := fun occurrence actor => ∃ exposure,
    exposureAt run occurrence exposure ∧ exposure.slot.owner = actor ∧ exposure.phaseFacts.untrusted = true
  available := fun occurrence actor resource => ∃ exposure,
    exposureAt run occurrence exposure ∧ exposure.slot.owner = actor ∧ exposure.resource = resource

/-- This optional lookup is over the already validated capability table.
Absence denotes a query outside its actual capability domain. Missing and
contradictory receipt decisions are rejected by checkedAuthority and logged by
ActualRun.admit before this projection can be constructed. -/
def receiptAuthority (run : AdmittedRun) (occurrence : Nat) (child : Process)
    (resource : Resource) (operation : IoOperation) : Option Bool :=
  (run.authority.find? fun row => decide
    (row.1 = AuthorityKey.mk occurrence child resource operation)).map Prod.snd

def descriptorModel (run : AdmittedRun) :
    ChildDescriptorAvailability Nat Process Handle Resource IoOperation where
  invokedChild := fun occurrence parent child => ∃ invocation ∈ run.machine.invocations,
    invocation.actual.occurrence = occurrence ∧ invocation.parent = parent ∧ invocation.child = child
  retainedAndInherited := fun occurrence parent child descriptor resource => ∃ exposure,
    exposureAt run occurrence exposure ∧ exposure.invocation.parent = parent ∧
    exposure.slot.owner = child ∧ exposure.opening.handle = descriptor ∧ exposure.resource = resource
  sensitive := fun occurrence descriptor resource => ∃ exposure,
    exposureAt run occurrence exposure ∧ exposure.opening.handle = descriptor ∧
    exposure.resource = resource ∧ exposure.resourceFacts.sensitive = true
  canIO := fun occurrence child descriptor resource operation => ∃ exposure,
    exposureAt run occurrence exposure ∧ exposure.slot.owner = child ∧
    exposure.opening.handle = descriptor ∧ exposure.resource = resource ∧
    exposure.slot.mode.allows operation = true
  intendedIO := receiptAuthority run

end CWE.DescriptorRuntime
