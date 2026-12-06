import Vulnology.Mod.StorageMediumRuntime

/-! Shared interpretation of one real captured storage record. This layer
does not execute, select a check, classify passwords or require sensitivity. -/
namespace CWE.StorageMediumRuntime

def handlingAtStorage {Occurrence : Type} (storage : Storage)
    (inScope reached : Occurrence → Prop) (selected : Occurrence → Bool)
    (sensitive critical : Nat → Prop) : DataHandling Occurrence Nat Carrier Resource Unit where
  inScope := inScope
  reached := reached
  information := fun _ => storage.carrier.information
  artifact := fun occurrence =>
    if selected occurrence then some (storage.carrier,.stored storage.resource) else none
  carries := DataProtectionProtocol.carries
  sensitive := sensitive
  critical := critical
  encryptedBefore := fun _ carrier _ value => DataProtectionProtocol.carries carrier value ∧ DataProtectionProtocol.encrypted carrier
  cleartext := fun carrier value => DataProtectionProtocol.carries carrier value ∧ DataProtectionProtocol.cleartext carrier
  cleartext_not_encrypted := by
    intro _ carrier _ value clear encrypted
    exact (DataProtectionProtocol.cleartext_iff_not_encrypted carrier).mp clear.2 encrypted.2

def machineAt (world : World) : Machine := ⟨world,[],[],[],[],[],[],[],[],[],none⟩

end CWE.StorageMediumRuntime
