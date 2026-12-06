import Vulnology.CWE.StorageMediumHandling
import Vulnology.Mod.PasswordConfigurationModel
import Vulnology.CWE.PasswordConfigurationRuntime

/-! Independent views consume only the metadata needed by that CWE predicate.
Models require an admitted original observation. Unused sensitive/critical
classifications are explicit interpretation parameters, never false defaults. -/
namespace CWE.PasswordConfigurationRuntime

def atOccurrence {request evaluation} (_ : Admitted request evaluation) (occurrence : Nat) : Prop :=
  occurrence = request.original.occurrence

def handling {request evaluation} (actual : Admitted request evaluation)
    (sensitive critical : Nat → Prop) :
    DataHandling Nat Nat StorageMediumRuntime.Carrier StorageMediumRuntime.Resource Unit :=
  StorageMediumRuntime.handlingAtStorage actual.storage
    (fun occurrence => atOccurrence actual occurrence ∧ actual.storage ∈ actual.actual.state.storage)
    (fun _ => actual.storage ∈ actual.actual.state.storage)
    (fun occurrence => decide (occurrence = request.original.occurrence)) sensitive critical

def configuration {request evaluation} (actual : Admitted request evaluation)
    (sensitive critical : Nat → Prop) :
    PasswordConfiguration Nat Nat StorageMediumRuntime.Carrier StorageMediumRuntime.Resource Unit where
  passwords := {
    handling := handling actual sensitive critical
    password := fun value => value = actual.value ∧ actual.field.password = some true }
  configurationFile := fun occurrence resource =>
    atOccurrence actual occurrence ∧ resource = actual.storage.resource ∧ actual.field.configuration = some true

/-- This admission is separate: a 258 check never consumes framework roles,
and a 13/555 check never consumes reader or knowledge metadata. -/
structure FrameworkObservation {request evaluation} (actual : Admitted request evaluation) where
  roles : FrameworkRoles
  known : CheckedInput.require Failure.unknownFramework actual.field.frameworks = .ok roles

def inspectFrameworks {request evaluation} (actual : Admitted request evaluation) :
    Except Failure (FrameworkObservation actual) :=
  match known : CheckedInput.require Failure.unknownFramework actual.field.frameworks with
  | .error reason => .error reason
  | .ok roles => .ok ⟨roles,known⟩

def frameworkModel {request evaluation} (actual : Admitted request evaluation)
    (view : FrameworkObservation actual) : PasswordConfigurationFrameworks Nat StorageMediumRuntime.Resource where
  aspNet := fun occurrence resource =>
    atOccurrence actual occurrence ∧ resource = actual.storage.resource ∧ view.roles.aspNet = true
  j2ee := fun occurrence resource =>
    atOccurrence actual occurrence ∧ resource = actual.storage.resource ∧ view.roles.j2ee = true

/-- Each retained actor has its own exact approved-domain, capability,
knowledge and snapshot-read provenance. There is no unknown-as-false field. -/
structure Reader {request evaluation} (actual : Admitted request evaluation) where
  actor : Nat
  knowsBefore : Bool
  domain : List Nat
  domainKnown : request.original.context.actors = some domain
  member : actor ∈ domain
  allowed : StorageMediumRuntime.capability request.original.context actor actual.storage.resource.key .read = .ok true
  knowledge : List (Nat × Bool)
  knowledgeKnown : actual.field.priorKnowledge = some knowledge
  known : CheckedInput.lookupUnique Failure.unknownKnowledge Failure.ambiguousKnowledge actor knowledge = .ok knowsBefore
  reading : ∃ located raw after,
    StorageMediumRuntime.rawRead request.original.context actual.storage.site
      (StorageMediumRuntime.machineAt actual.storage.snapshot) = .ok (located,raw) after ∧
    located.key = actual.storage.resource.key ∧ actual.storage.handle ∈ located.handles

/-- Every original actor's capability is checked. A known denied capability
excludes that actor before knowledge admission; absent knowledge remains an
error precisely for the actors that might read this actual storage. -/
def inspectReaderRows {request evaluation} (actual : Admitted request evaluation) :
    Except Failure (List (Reader actual)) := do
  match domainKnown : request.original.context.actors with
  | none => throw .unknownActors
  | some actors =>
      if !actors.Nodup then throw .duplicateActor
      let candidates ← actors.attach.mapM fun actor => do
        match allowed : StorageMediumRuntime.capability request.original.context actor.val
            actual.storage.resource.key .read with
        | .error reason => throw (.storage reason)
        | .ok false => pure none
        | .ok true =>
            match knowledgeKnown : actual.field.priorKnowledge with
            | none => throw .unknownKnowledge
            | some knowledge =>
                match known : CheckedInput.lookupUnique Failure.unknownKnowledge Failure.ambiguousKnowledge actor.val knowledge with
                | .error reason => throw reason
                | .ok knowsBefore =>
                    match reading : StorageMediumRuntime.rawRead request.original.context actual.storage.site
                        (StorageMediumRuntime.machineAt actual.storage.snapshot) with
                    | .error reason _ => throw (.storage reason)
                    | .ok (located,raw) after =>
                        if same : located.key = actual.storage.resource.key ∧ actual.storage.handle ∈ located.handles then
                          pure (some ⟨actor.val,knowsBefore,actors,domainKnown,actor.property,allowed,
                            knowledge,knowledgeKnown,known,⟨located,raw,after,reading,same⟩⟩)
                        else throw .inconsistentReading
      pure (candidates.filterMap id)

structure ReaderObservation {request evaluation} (actual : Admitted request evaluation) where
  readers : List (Reader actual)
  known : inspectReaderRows actual = .ok readers

def inspectReaders {request evaluation} (actual : Admitted request evaluation) :
    Except Failure (ReaderObservation actual) :=
  match known : inspectReaderRows actual with
  | .error reason => .error reason
  | .ok readers => .ok ⟨readers,known⟩

/-- The model's actor type is precisely the admitted complete actor domain.
There is no total Nat map assigning false to unknown actors/knowledge rows. A
rawRead above is a pure capability witness over the retained snapshot; it does
not append an attack/read command or change the original evaluation. -/
def exposureModel {request evaluation} (actual : Admitted request evaluation)
    (view : ReaderObservation actual) :
    PasswordConfigurationExposure Nat Nat StorageMediumRuntime.Resource (Fin view.readers.length) where
  mightRead := fun occurrence actor resource =>
    atOccurrence actual occurrence ∧ resource = actual.storage.resource
  knowsBefore := fun occurrence actor value =>
    atOccurrence actual occurrence ∧ value = actual.value ∧ view.readers[actor.val].knowsBefore = true

inductive Inspection where
  | bytes | frameworks | readers
  deriving DecidableEq

structure ViewSummary where
  inspection : Inspection
  status : ObservationStatus
  deriving DecidableEq

abbrev ViewAudit := AuditedEvaluation.Audit ViewSummary

def recordView {Value} (inspection : Inspection) (occurrence : Nat)
    (result : Except Failure Value) (history : List ViewAudit) : Except Failure Value × List ViewAudit :=
  AuditedEvaluation.record (fun (outcome : Except Failure Value) => ⟨inspection,match outcome with
    | .ok _ => .admitted
    | .error reason => .error reason⟩) occurrence result history

def observeFrameworks {request evaluation} (actual : Admitted request evaluation) (history : List ViewAudit) :
    Except Failure (FrameworkObservation actual) × List ViewAudit :=
  recordView .frameworks request.original.occurrence (inspectFrameworks actual) history

def observeReaders {request evaluation} (actual : Admitted request evaluation) (history : List ViewAudit) :
    Except Failure (ReaderObservation actual) × List ViewAudit :=
  recordView .readers request.original.occurrence (inspectReaders actual) history

end CWE.PasswordConfigurationRuntime
