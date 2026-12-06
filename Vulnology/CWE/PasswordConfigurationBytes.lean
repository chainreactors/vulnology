import Vulnology.Mod.PasswordConfigurationRuntime
import Vulnology.CWE.DataHandlingInformation

/-! Only the exact-value view consumes bytes. Unknown bytes or unsupported
encodings do not prevent independent 260/13/555 observations. -/
namespace CWE.PasswordConfigurationRuntime

structure ByteValue {request evaluation} (actual : Admitted request evaluation) where
  value : PasswordValue
  identity : value.id = actual.value
  octets : value.bytes.all (fun octet => decide (octet < 256)) = true

def selectedValueEntry {request evaluation} (actual : Admitted request evaluation) : Except Failure ValueEntry := do
  let entries ← CheckedInput.require .unknownValues request.values
  validateValues entries
  CheckedInput.lookupUnique .unknownValue .ambiguousValue actual.value
    (entries.map fun entry => (entry.value.id,entry))

def inspectRawBytes {request evaluation} (actual : Admitted request evaluation) :
    Except Failure (ByteValue actual) := do
  let entry ← selectedValueEntry actual
  let encoding ← CheckedInput.require .unknownEncoding entry.encoding
  match encoding with
  | .codeUnits _ => throw .unsupportedEncoding
  | .rawOctets =>
      if identity : entry.value.id = actual.value then
        if octets : entry.value.bytes.all (fun octet => decide (octet < 256)) = true then
          pure ⟨entry.value,identity,octets⟩
        else throw .invalidOctet
      else throw .inconsistentValueIdentity

structure ByteObservation {request evaluation} (actual : Admitted request evaluation) where
  raw : ByteValue actual
  known : inspectRawBytes actual = .ok raw

def inspectBytes {request evaluation} (actual : Admitted request evaluation) :
    Except Failure (ByteObservation actual) :=
  match known : inspectRawBytes actual with
  | .error reason => .error reason
  | .ok raw => .ok ⟨raw,known⟩

def byteValues : PasswordByteValues PasswordValue := ⟨PasswordValue.bytes⟩

def byteConfiguration {request evaluation} (actual : Admitted request evaluation)
    (view : ByteObservation actual) (sensitive critical : Nat → Prop) :
    PasswordConfiguration Nat PasswordValue StorageMediumRuntime.Carrier StorageMediumRuntime.Resource Unit where
  passwords := {
    handling := (handling actual sensitive critical).representInformation
      (fun _ => view.raw.value) PasswordValue.id (fun _ => view.raw.identity)
    password := fun value => value = view.raw.value ∧
      (configuration actual sensitive critical).passwords.password value.id }
  configurationFile := (configuration actual sensitive critical).configurationFile

def observeBytes {request evaluation} (actual : Admitted request evaluation) (history : List ViewAudit) :
    Except Failure (ByteObservation actual) × List ViewAudit :=
  recordView .bytes request.original.occurrence (inspectBytes actual) history

theorem exact_value_bytes {request evaluation} (actual : Admitted request evaluation)
    (view : ByteObservation actual) :
    byteValues.bytes view.raw.value = view.raw.value.bytes ∧
    view.raw.value.id = actual.value ∧
    view.raw.value.bytes.all (fun octet => decide (octet < 256)) = true :=
  ⟨rfl,view.raw.identity,view.raw.octets⟩

theorem empty_configuration_implies_exact_empty {request evaluation} (actual : Admitted request evaluation)
    (view : ByteObservation actual) (sensitive critical : Nat → Prop)
    (empty : EmptyPasswordInConfigurationFile (byteConfiguration actual view sensitive critical)
      byteValues request.original.occurrence) : view.raw.value.bytes = [] := by
  obtain ⟨_,_,_,empty⟩ := empty
  exact empty

theorem byte_configuration_same_original_field {request evaluation} (actual : Admitted request evaluation)
    (view : ByteObservation actual) (sensitive critical : Nat → Prop) :
    (byteConfiguration actual view sensitive critical).ConfiguredAt request.original.occurrence
      actual.storage.carrier actual.storage.resource := by
  refine ⟨⟨rfl,view.raw.identity,actual.actual.passwordKnown⟩,?_,rfl,rfl,actual.actual.configurationKnown⟩
  refine ⟨⟨rfl,actual.actual.member⟩,actual.actual.member,?_,?_⟩
  · simp [byteConfiguration,DataHandling.representInformation,handling,StorageMediumRuntime.handlingAtStorage]
  · change DataProtectionProtocol.carries actual.storage.carrier view.raw.value.id
    rw [view.raw.identity]
    exact DataProtectionProtocol.carries_information _

theorem empty_configuration_classification_iff {request evaluation} (actual : Admitted request evaluation)
    (view : ByteObservation actual) (sensitive critical : Nat → Prop) :
    EmptyPasswordInConfigurationFile (byteConfiguration actual view sensitive critical) byteValues request.original.occurrence ↔
      view.raw.value.bytes = [] := by
  constructor
  · exact empty_configuration_implies_exact_empty actual view sensitive critical
  · intro empty
    exact ⟨actual.storage.carrier,actual.storage.resource,
      byte_configuration_same_original_field actual view sensitive critical,empty⟩

theorem byte_audit_preserves_history {request evaluation} (actual : Admitted request evaluation)
    (history : List ViewAudit) :
    (observeBytes actual history).2 = history ++ [⟨request.original.occurrence,
      ⟨.bytes,match inspectBytes actual with
        | .ok _ => .admitted
        | .error reason => .error reason⟩⟩] := by
  cases inspected : inspectBytes actual <;>
    simp only [observeBytes,recordView,inspected,AuditedEvaluation.record]

end CWE.PasswordConfigurationRuntime
