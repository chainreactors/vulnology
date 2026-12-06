namespace CWE.StorageMediumRuntime

/-- The extracted implementation is definitionally equal to the complete old
public handling body. This is the old record literal, preserved verbatim. -/
theorem handling_refactor_definitionally_equal {request focus} (actual : Admitted request focus)
    (sensitive critical : Nat → Prop) :
    handling actual sensitive critical = (show DataHandling Unit Nat Carrier Resource Unit from {
  inScope := fun _ => actual.checked ∈ actual.state.checks ∧ actual.storage ∈ actual.state.storage
  reached := fun _ => actual.storage ∈ actual.state.storage
  information := fun _ => actual.storage.carrier.information
  artifact := fun _ => some (actual.storage.carrier,.stored actual.storage.resource)
  carries := DataProtectionProtocol.carries
  sensitive := sensitive
  critical := critical
  encryptedBefore := fun _ carrier _ value => DataProtectionProtocol.carries carrier value ∧ DataProtectionProtocol.encrypted carrier
  cleartext := fun carrier value => DataProtectionProtocol.carries carrier value ∧ DataProtectionProtocol.cleartext carrier
  cleartext_not_encrypted := by
    intro _ carrier _ value clear encrypted
    exact (DataProtectionProtocol.cleartext_iff_not_encrypted carrier).mp clear.2 encrypted.2
}) := rfl

theorem machineAt_refactor_definitionally_equal (world : World) :
    machineAt world = ⟨world,[],[],[],[],[],[],[],[],[],none⟩ := rfl

end CWE.StorageMediumRuntime
