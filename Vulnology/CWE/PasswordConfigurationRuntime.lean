import Vulnology.CWE.StorageMediumHandling
import Vulnology.Mod.PasswordConfigurationModel

/-! Thin typed-field admission over one original storage evaluation. This does
not parse Java, C#, XML or arbitrary configuration text. The closed typed AST
approves the meaning of one exact occurrence/file/version/literal slot. Nat
carrier identities remain symbolic; raw octets are checked separately. -/
namespace CWE.PasswordConfigurationRuntime

structure PasswordValue where
  id : Nat
  bytes : List Nat
  deriving DecidableEq

inductive Encoding where
  | rawOctets
  | codeUnits (codec : Nat)
  deriving DecidableEq

structure ValueEntry where
  value : PasswordValue
  encoding : Option Encoding
  deriving DecidableEq

structure FieldKey where
  occurrence : Nat
  version : Nat
  node : Nat
  canonicalPath : StorageMediumRuntime.Path
  field : Nat
  slot : Nat
  deriving DecidableEq

private instance : BEq FieldKey := ⟨fun left right => decide (left = right)⟩

inductive FieldValue where
  | present (id : Nat)
  | knownAbsent
  | externalReference
  deriving DecidableEq

structure FrameworkRoles where
  aspNet : Bool
  j2ee : Bool
  deriving DecidableEq

structure TypedField where
  key : FieldKey
  configuration : Option Bool
  password : Option Bool
  value : FieldValue
  frameworks : Option FrameworkRoles
  priorKnowledge : Option (List (Nat × Bool))
  deriving DecidableEq

inductive Failure where
  | runtimeUnavailable | unknownStorage
  | occurrenceMismatch | versionMismatch | siteMismatch | resourceMismatch
  | unknownField | ambiguousField | unknownFields
  | unknownConfigurationRole | unknownPasswordRole
  | knownAbsentValue | unresolvedExternalValue
  | unknownValues | unknownValue | ambiguousValue | duplicateValueIdentity
  | inconsistentValueIdentity | unknownEncoding | unsupportedEncoding | invalidOctet
  | unknownSlot | handleMismatch | informationMismatch
  | unknownFramework
  | unknownActors | duplicateActor | unknownKnowledge | ambiguousKnowledge
  | inconsistentReading
  | storage (reason : StorageMediumRuntime.Failure)
  deriving DecidableEq

structure Request where
  original : StorageMediumRuntime.Request
  storage : Nat
  field : FieldKey
  fields : Option (List TypedField)
  values : Option (List ValueEntry)

/-- Validate the closed ledger, including unused entries. Equal duplicates are
ambiguous too. An ID cannot acquire new bytes by changing another field. -/
def validateValues (entries : List ValueEntry) : Except Failure Unit := do
  for entry in entries do
    match entries.filter (fun other => decide (other.value.id = entry.value.id)) with
    | [_] => pure ()
    | matchingEntries =>
        if matchingEntries.all (fun other => decide (other.value = entry.value)) then
          throw .duplicateValueIdentity
        else throw .inconsistentValueIdentity

/-- Every outcome shares the actual immutable source record, even when
known non-applicability makes secret-value metadata unnecessary. -/
structure BoundField (request : Request) (evaluation : StorageMediumRuntime.Evaluation) where
  state : StorageMediumRuntime.State
  evaluated : evaluation.state = .ok state
  storage : StorageMediumRuntime.Storage
  member : storage ∈ state.storage
  field : TypedField
  selected : field.key = request.field

structure PasswordObservation (request : Request) (evaluation : StorageMediumRuntime.Evaluation)
    extends BoundField request evaluation where
  configurationKnown : field.configuration = some true
  passwordKnown : field.password = some true
  identity : Nat
  fieldIdentity : field.value = .present identity
  carried : DataProtectionProtocol.carries storage.carrier identity

inductive CoreOutcome (request : Request) (evaluation : StorageMediumRuntime.Evaluation) where
  | notConfiguration (bound : BoundField request evaluation)
      (known : bound.field.configuration = some false)
  | notPassword (bound : BoundField request evaluation)
      (configuration : bound.field.configuration = some true)
      (known : bound.field.password = some false)
  | configured (actual : PasswordObservation request evaluation)

/-- No command is inserted. Unknown roles remain errors. Explicitly known
non-configuration/non-password fields return before loading irrelevant data. -/
def inspectRaw (request : Request) (evaluation : StorageMediumRuntime.Evaluation) :
    Except Failure (CoreOutcome request evaluation) := do
  match evaluated : evaluation.state with
  | .error _ => throw .runtimeUnavailable
  | .ok state =>
      if present : request.storage < state.storage.length then
        let storage := state.storage[request.storage]
        if request.field.occurrence ≠ request.original.occurrence then throw .occurrenceMismatch
        if request.field.version ≠ storage.resource.version ∨
            storage.snapshot.version ≠ storage.resource.version then throw .versionMismatch
        if storage.site ≠ .file request.field.canonicalPath then throw .siteMismatch
        if storage.resource.key ≠ .file request.field.node then throw .resourceMismatch
        let fields ← CheckedInput.require .unknownFields request.fields
        let field ← CheckedInput.lookupUnique .unknownField .ambiguousField request.field
          (fields.map fun field => (field.key,field))
        if selected : field.key = request.field then
          let bound : BoundField request evaluation :=
            ⟨state,evaluated,storage,List.getElem_mem present,field,selected⟩
          match configuration : field.configuration with
          | none => throw .unknownConfigurationRole
          | some false => pure (.notConfiguration bound configuration)
          | some true =>
              match password : field.password with
              | none => throw .unknownPasswordRole
              | some false => pure (.notPassword bound configuration password)
              | some true =>
                  match fieldIdentity : field.value with
                  | .knownAbsent => throw .knownAbsentValue
                  | .externalReference => throw .unresolvedExternalValue
                  | .present identity =>
                      let located ← (StorageMediumRuntime.locate request.original.context storage.snapshot storage.site).mapError Failure.storage
                      let handle ← CheckedInput.require .unknownSlot located.handles[field.key.slot]?
                      if handle ≠ storage.handle then throw .handleMismatch
                      if located.site ≠ storage.site ∨ located.key ≠ storage.resource.key then throw .resourceMismatch
                      if carried : DataProtectionProtocol.carries storage.carrier identity then
                        pure (.configured ⟨bound,configuration,password,identity,fieldIdentity,carried⟩)
                      else throw .informationMismatch
        else throw .unknownField
      else throw .unknownStorage

structure Evaluation (request : Request) where
  runtime : StorageMediumRuntime.Evaluation
  observation : Except Failure (CoreOutcome request runtime)

/-- Exactly one call to the original evaluator. A later original command
failure can coexist with an earlier admitted historical configuration fact. -/
def evaluate (request : Request) : Evaluation request :=
  let runtime := StorageMediumRuntime.evaluate request.original
  ⟨runtime,inspectRaw request runtime⟩

/-- All models require this proof-carrying view of an actual successful
inspection in the one original evaluation. A caller cannot manufacture bytes,
roles or fields merely by constructing an Observation record. -/
structure Admitted (request : Request) (evaluation : Evaluation request) where
  canonical : evaluation = evaluate request
  actual : PasswordObservation request evaluation.runtime
  accepted : evaluation.observation = .ok (.configured actual)

abbrev Admitted.storage {request evaluation} (actual : Admitted request evaluation) := actual.actual.storage
abbrev Admitted.field {request evaluation} (actual : Admitted request evaluation) := actual.actual.field
abbrev Admitted.value {request evaluation} (actual : Admitted request evaluation) := actual.storage.carrier.information
abbrev Admitted.carried {request evaluation} (actual : Admitted request evaluation) := actual.actual.carried

/-- Preserve all three outcomes: configured evidence, explicitly known
non-applicability, or the original typed observation error. No Boolean view
combines an error with a known non-applicable result. This does not execute. -/
def admit (request : Request) (evaluation : Evaluation request)
    (canonical : evaluation = evaluate request) : Except Failure (Option (Admitted request evaluation)) :=
  match accepted : evaluation.observation with
  | .ok (.configured actual) => .ok (some ⟨canonical,actual,accepted⟩)
  | .ok (.notConfiguration _ _) => .ok none
  | .ok (.notPassword _ _ _) => .ok none
  | .error reason => .error reason

inductive ObservationStatus where
  | admitted | notConfiguration | notPassword
  | error (reason : Failure)
  deriving DecidableEq

structure Summary where
  storage : StorageMediumRuntime.Summary
  observation : ObservationStatus

abbrev Audit := AuditedEvaluation.Audit Summary

def summarize {request} (evaluation : Evaluation request) : Summary :=
  ⟨StorageMediumRuntime.summarize evaluation.runtime,
    match evaluation.observation with
    | .ok (.configured _) => .admitted
    | .ok (.notConfiguration _ _) => .notConfiguration
    | .ok (.notPassword _ _ _) => .notPassword
    | .error reason => .error reason⟩

def execute (operation : (request : Request) → Evaluation request)
    (request : Request) (history : List Audit) : Evaluation request × List Audit :=
  AuditedEvaluation.record summarize request.original.occurrence (operation request) history

abbrev BindingComplete {request} (evaluation : Evaluation request) : Prop :=
  evaluation.runtime.error = none ∧ evaluation.runtime.continuation = .complete ∧
    ∃ actual, evaluation.observation = .ok actual

end CWE.PasswordConfigurationRuntime
