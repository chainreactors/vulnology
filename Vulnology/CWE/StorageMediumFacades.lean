import Vulnology.CWE.StorageMediumModel
import Vulnology.CWE.StorageMediumOperations
import Vulnology.CWE.FileStoreOperations
import Vulnology.CWE.ControlAuditRuntime
import Vulnology.CWE.StorageMediumRuntime

/-! Domain facades share the authoritative stores. Registry values resolve
under a real rooted namespace; widgets bind actual checked heap pointers.
No platform tag grants a role to an unrelated carrier. -/
namespace CWE.StorageMediumRuntime

def registry (world : World) (id : Nat) : Except Failure Registry := do
  let registries ← CheckedInput.require .unknownRegistries world.registries
  if !(registries.map Registry.id).Nodup then throw .duplicateRegistry
  CheckedInput.lookupUnique .unknownRegistry .ambiguousRegistry id
    (registries.map fun registry => (registry.id,registry))

def rootedValue (context : Context) (world : World) (registry : Registry)
    (relative : Path) : Except Failure Located := do
  let root ← (FileInformationRuntime.resolveWithRoutes context.routes world.store registry.root).mapError Failure.file
  if root.node.body ≠ .directory then throw (.file .notDirectory)
  let actual ← locate context world (.file (root.canonical ++ relative))
  match actual.site with
  | .file path =>
      if !root.canonical.isPrefixOf path then throw .registryEscape
      pure actual
  | _ => throw .wrongMedium

def registryValue (context : Context) (world : World) (registry : Registry)
    (relative : Path) : Except Failure Located := do
  let actual ← rootedValue context world registry relative
  match actual.site with
  | .file path => if path ∈ registry.values then pure actual else throw .notRegistryValue
  | _ => throw .wrongMedium

def widget (world : World) (id : Nat) : Except Failure Widget := do
  let widgets ← CheckedInput.require .unknownWidgets world.widgets
  if !(widgets.map Widget.id).Nodup then throw .duplicateWidget
  CheckedInput.lookupUnique .unknownWidget .ambiguousWidget id (widgets.map fun widget => (widget.id,widget))

def registryRole (context : Context) (storage : Storage) : Except Failure Unit := do
  let registries ← CheckedInput.require .unknownRegistries storage.snapshot.registries
  if !(registries.map Registry.id).Nodup then throw .duplicateRegistry
  let mut found := false
  for registry in registries do
    let root ← (FileInformationRuntime.resolveWithRoutes context.routes storage.snapshot.store registry.root).mapError Failure.file
    if root.node.body ≠ .directory then throw (.file .notDirectory)
    for path in registry.values do
      let actual ← locate context storage.snapshot (.file path)
      match actual.site with
      | .file canonical =>
          if !root.canonical.isPrefixOf canonical then throw .registryEscape
          if actual.key = storage.resource.key then found := true
      | _ => throw .wrongMedium
  if !found then throw .notRegistryValue

def widgetRole (context : Context) (storage : Storage) : Except Failure Unit := do
  let widgets ← CheckedInput.require .unknownWidgets storage.snapshot.widgets
  if !(widgets.map Widget.id).Nodup then throw .duplicateWidget
  let mut found := false
  for widget in widgets do
    let actual ← locate context storage.snapshot (.memory widget.pointer)
    if actual.key = storage.resource.key then found := true
  if !found then throw .notWidgetBuffer

/-- Every applicable intended decision is independently known. False read
permission skips key recovery, but never supplies missing write/erase decisions.
Trial writes/erasures run the same primitive against this exact snapshot. -/
def validateAccess (context : Context) (storage : Storage) : Action Unit := do
  let actors ← ofExcept (CheckedInput.require .unknownActors context.actors)
  if !actors.Nodup then throw .duplicateActor
  for actor in actors do
    let read ← ofExcept (capability context actor storage.resource.key .read)
    let intendedRead ← ofExcept (readPolicy context actor storage.carrier.information)
    let write ← ofExcept (capability context actor storage.resource.key .write)
    let erase ← ofExcept (capability context actor storage.resource.key .erase)
    let _ ← ofExcept (writePolicy context actor storage.resource.key)
    if read then
      let _ ← rawRead context storage.site
      if !intendedRead then
        let _ ← ofExcept (recoverCarrier context.knownKeys actor storage.carrier)
    if write then
      -- Same original words are a valid concrete overwrite witness.
      let actual ← ofExcept (locate context storage.snapshot storage.site)
      let carriers ← ofExcept (actual.handles.mapM fun handle =>
        (StorageMediumOperations.decode storage.codec handle).mapError Failure.operation)
      let _ ← ofExcept (writeSite context storage.snapshot storage.site carriers)
    if erase then
      let _ ← ofExcept (removeSite context storage.snapshot storage.site)

def validateCheck (context : Context) (focus : Focus) (storage : Storage) : Action Checked := do
  match focus with
  | .password =>
      let _ ← ofExcept (validatePasswords context storage.snapshot)
      pure ⟨focus,storage,none,none⟩
  | .nativeACL =>
      let _ ← ofExcept (sensitivity context storage.carrier.information)
      let mechanism ← ofExcept (native context storage.resource.key)
      pure ⟨focus,storage,some mechanism,none⟩
  | .access =>
      let _ ← ofExcept (sensitivity context storage.carrier.information)
      validateAccess context storage
      pure ⟨focus,storage,none,none⟩
  | .file | .registry | .memory | .gui | .executable =>
      let _ ← ofExcept (sensitivity context storage.carrier.information)
      match focus with
      | .file =>
          match storage.resource.key with
          | .file _ => pure ()
          | _ => throw .wrongMedium
          pure ⟨focus,storage,none,none⟩
      | .registry =>
          ofExcept (registryRole context storage)
          pure ⟨focus,storage,none,none⟩
      | .memory =>
          match storage.resource.key with
          | .memory _ _ => pure ()
          | _ => throw .wrongMedium
          pure ⟨focus,storage,none,none⟩
      | .gui =>
          ofExcept (widgetRole context storage)
          pure ⟨focus,storage,none,none⟩
      | .executable =>
          match storage.site with
          | .file path =>
              let budget ← ofExcept (CheckedInput.require .unknownBudget context.imageBudget)
              let image ← ofExcept (executeImage context storage.snapshot path budget)
              pure ⟨focus,storage,none,some image⟩
          | _ => throw .wrongMedium
      | _ => throw .wrongMedium

end CWE.StorageMediumRuntime
