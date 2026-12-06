import Vulnology.CWE.DescriptorReceipts

/-! Checked descriptor operations over the original file state. Open modes
are granted at the original real open, independently of a child's intended
authority. Inherited I/O resolves the SAME original live handle; it is not a
fresh path-open and does not recheck the child's path ACL. -/
namespace CWE.DescriptorRuntime

def fromFile (result : Except FileInformationRuntime.Failure Value) : Except Failure Value :=
  result.mapError Failure.file
def process (machine : Machine) (reference : Nat) : Except Failure Process :=
  (ProcessInformationRuntime.process machine.processes.processes reference).mapError Failure.process
def phase (machine : Machine) (owner : Process) : Except Failure Phase :=
  CheckedInput.lookupUnique .missingPhase .ambiguousPhase owner.reference machine.phases
def slot (machine : Machine) (owner descriptor : Nat) : Except Failure Slot :=
  CheckedInput.lookupUnique .unknownSlot .duplicateSlot (owner,descriptor)
    (machine.slots.map fun actual => ((actual.owner.reference,actual.descriptor),actual))
def opening (machine : Machine) (actual : Slot) : Except Failure Opening := do
  let original ← CheckedInput.require .missingOrigin machine.openings[actual.opening]?
  if original.mode ≠ actual.mode then throw .inconsistentOrigin
  pure original

/-- Current resource is reconstructed from the current authoritative state.
The opening's historical snapshot is never substituted after a write. -/
def currentResource (machine : Machine) (original : Opening) : Except Failure Resource := do
  let handle ← fromFile (FileInformationRuntime.unique .unknownHandle .ambiguousHandle
    original.handle.number (machine.files.handles.map fun handle => (handle.number,handle)))
  if handle ≠ original.handle then throw .inconsistentOrigin
  let target ← fromFile (FileInformationRuntime.held machine.files handle.number)
  let root ← fromFile (FileInformationRuntime.nodeById machine.files.store 0)
  if root.parent ≠ none || root.body ≠ .directory then throw .inconsistentResource
  let canonical ← fromFile (FileInformationRuntime.walk machine.files.store root handle.path)
  if target.node ≠ canonical then throw .inconsistentResource
  if target.node.body = .directory then throw .notFile
  pure ⟨machine.version,machine.files.store,target.canonical,target.node⟩
def resourceKey (actual : Resource) : ResourceKey := ⟨actual.path,actual.node.id⟩
def resolveSlot (machine : Machine) (owner descriptor : Nat) : Except Failure (Slot × Opening × Resource) := do
  let actualOwner ← process machine owner
  let actual ← slot machine owner descriptor
  if actual.owner ≠ actualOwner then throw .inconsistentOrigin
  let original ← opening machine actual
  let resource ← currentResource machine original
  pure (actual,original,resource)

def emit (event : Event) : Action Unit :=
  modify fun machine => {machine with trace := machine.trace ++ [event]}

def grantMode (context : Context) (owner : Process) (resource : Resource) (mode : Mode) : Except Failure Unit := do
  if mode.allows .read then
    fromFile (FileInformationRuntime.authorize context.files owner.reference resource.path .read)
  if mode.allows .write then
    let authority ← CheckedInput.require .unknownWriteAuthority context.writeAuthority
    let allowed ← CheckedInput.lookupUnique .missingWriteAuthority .ambiguousWriteAuthority
      (owner.reference,resource.path) authority
    if !allowed then throw .writeDenied
    fromFile (FileInformationRuntime.permissionToWrite context.files resource.path)

def openDescriptor (context : Context) (index owner : Nat) (path : Path) (descriptor : Nat)
    (requestedMode : Option Mode) (requestedFlags : Option Flags) : Action Unit := do
  let mode ← ofExcept (CheckedInput.require .unknownMode requestedMode)
  let flags ← ofExcept (CheckedInput.require .unknownFlags requestedFlags)
  if descriptor < 3 then throw .unsupportedStandardDescriptor
  let machine ← get
  let actor ← ofExcept (process machine owner)
  if (owner,descriptor) ∈ machine.usedSlots then throw (.unsupportedInput .descriptorReuse)
  let resolved ← ofExcept (fromFile (FileInformationRuntime.resolve context.files machine.files.store path))
  if resolved.node.body = .directory then throw .notFile
  ofExcept (grantMode context actor
    ⟨machine.version + 1,machine.files.store,resolved.canonical,resolved.node⟩ mode)
  let handleNumber := machine.openings.length
  let next ← ofExcept (fromFile (FileInformationRuntime.step false context.files owner machine.files
    (.open path handleNumber)))
  modify fun machine => {machine with files := next,version := machine.version + 1}
  let handle ← ofExcept (fromFile (FileInformationRuntime.unique .unknownHandle .ambiguousHandle
    handleNumber (next.handles.map fun handle => (handle.number,handle))))
  let target ← ofExcept (fromFile (FileInformationRuntime.held next handle.number))
  if target.node.body = .directory then throw .notFile
  let resource : Resource := ⟨machine.version + 1,next.store,target.canonical,target.node⟩
  let original : Opening := ⟨index,actor,descriptor,handle,resource,mode,flags⟩
  let bound : Slot := ⟨actor,descriptor,machine.openings.length,mode,flags⟩
  modify fun machine => {machine with
    slots := machine.slots ++ [bound],usedSlots := machine.usedSlots ++ [(owner,descriptor)],
    openings := machine.openings ++ [original]}
  emit .opened

def retainLiveHandles (files : FileInformationRuntime.State) (slots : List Slot) (openings : List Opening) :
    Except Failure FileInformationRuntime.State := do
  let originals ← slots.mapM fun slot => do
    let original ← CheckedInput.require .missingOrigin openings[slot.opening]?
    if original.mode ≠ slot.mode then throw .inconsistentOrigin
    pure original
  pure {files with handles := files.handles.filter (fun handle =>
    originals.any (fun original => decide (original.handle = handle)))}

def closeDescriptor (owner descriptor : Nat) : Action Unit := do
  let machine ← get
  let _ ← ofExcept (resolveSlot machine owner descriptor)
  let slots := machine.slots.filter fun slot => !(slot.owner.reference == owner && slot.descriptor == descriptor)
  let files ← ofExcept (retainLiveHandles machine.files slots machine.openings)
  modify fun machine => {machine with slots := slots,files := files}
  emit .closed

def setFlags (owner descriptor : Nat) (available : Option Flags) : Action Unit := do
  let flags ← ofExcept (CheckedInput.require .unknownFlags available)
  let machine ← get
  let _ ← ofExcept (resolveSlot machine owner descriptor)
  modify fun machine => {machine with slots := machine.slots.map fun slot =>
    if slot.owner.reference = owner ∧ slot.descriptor = descriptor then {slot with flags := flags} else slot}
  emit .flagsChanged

def readDescriptor (owner descriptor : Nat) : Action Unit := do
  let machine ← get
  let (actual,original,resource) ← ofExcept (resolveSlot machine owner descriptor)
  if !actual.mode.allows .read then throw .descriptorModeDenied
  let artifact := FileInformationRuntime.artifact resource.snapshot ⟨resource.path,resource.node⟩
  modify fun machine => {machine with readings := machine.readings ++
    [⟨actual.owner,actual,original,resource,artifact⟩]}
  emit .read

def writeDescriptor (owner descriptor : Nat) (body : FileInformationRuntime.Body) : Action Unit := do
  let machine ← get
  let (actual,original,before) ← ofExcept (resolveSlot machine owner descriptor)
  if !actual.mode.allows .write then throw .descriptorModeDenied
  if body = .directory then throw .notFile
  let store := FileInformationRuntime.replace machine.files.store before.node.id body
  modify fun machine => {machine with version := machine.version + 1,files := {machine.files with store := store}}
  let after ← ofExcept (currentResource (← get) original)
  modify fun machine => {machine with writings := machine.writings ++
    [⟨actual.owner,actual,original,before,after,body⟩]}
  emit .written

structure ExposurePlan where
  slot : Slot
  opening : Opening
  resource : Resource
  resourceFacts : ResourceFacts
  phaseFacts : PhaseFacts
  authority : List (IoOperation × Bool)
  deriving DecidableEq

/-- A private audience is checked against every known authority row for this
actual canonical resource, including actors/phases other than the current
child. Membership and trust are independent host facts; neither is inferred
from an authority decision or from an absent metadata table. -/
def validatePrivateAudience (context : Context) (machine : Machine) (resource : Resource)
    (facts : ResourceFacts) : Except Failure Unit := do
  let authority ← CheckedInput.require .unknownAuthority context.authority
  let phases ← CheckedInput.require .unknownPhases context.phases
  for (key,intended) in authority do
    if key.2.2.1 = resourceKey resource then
      let _ ← process machine key.1
      let actor ← CheckedInput.lookupUnique .unknownPhase .ambiguousPhase (key.1,key.2.1) phases
      if facts.productOnly && intended && !actor.productMember then throw .inconsistentPrivateAuthority

def planExposure (context : Context) (machine : Machine) (nextPhase : Phase) (actual : Slot) :
    Except Failure ExposurePlan := do
  let original ← opening machine actual
  let resource ← currentResource machine original
  let resources ← CheckedInput.require .unknownResources context.resources
  let facts ← CheckedInput.lookupUnique .unknownResource .ambiguousResource (resourceKey resource) resources
  validatePrivateAudience context machine resource facts
  let phases ← CheckedInput.require .unknownPhases context.phases
  let actor ← CheckedInput.lookupUnique .unknownPhase .ambiguousPhase (actual.owner.reference,nextPhase) phases
  let authority ← CheckedInput.require .unknownAuthority context.authority
  let decisions ← [IoOperation.read,.write].filterMapM fun operation => do
    if !actual.mode.allows operation then return none
    let intended ← CheckedInput.lookupUnique .missingAuthority .ambiguousAuthority
      (actual.owner.reference,nextPhase,resourceKey resource,operation) authority
    if facts.productOnly && intended && !actor.productMember then throw .inconsistentPrivateAuthority
    pure (some (operation,intended))
  pure ⟨actual,original,resource,facts,actor,decisions⟩

end CWE.DescriptorRuntime
