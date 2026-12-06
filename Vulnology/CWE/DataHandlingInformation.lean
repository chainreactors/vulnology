import Vulnology.CWE.DataProtectionModel

/-! Change only an information representation through an approved exact
projection. The existing carrier, resource, execution and protection meanings
are reused. This does not invent a value when interpretation is unavailable. -/
namespace CWE.DataHandling

def representInformation (source : DataHandling Occurrence Information Carrier Resource Channel)
    (information : Occurrence → Represented) (project : Represented → Information)
    (_same : ∀ occurrence, project (information occurrence) = source.information occurrence) :
    DataHandling Occurrence Represented Carrier Resource Channel where
  inScope := source.inScope
  reached := source.reached
  information := information
  artifact := source.artifact
  carries := fun carrier value => source.carries carrier (project value)
  sensitive := fun value => source.sensitive (project value)
  critical := fun value => source.critical (project value)
  encryptedBefore := fun occurrence carrier location value =>
    source.encryptedBefore occurrence carrier location (project value)
  cleartext := fun carrier value => source.cleartext carrier (project value)
  cleartext_not_encrypted := by
    intro occurrence carrier location value clear encrypted
    exact source.cleartext_not_encrypted occurrence carrier location (project value) clear encrypted

end CWE.DataHandling
