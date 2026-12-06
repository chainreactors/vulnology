/-! Actual information at a storage/transmission boundary. Labels and absent
attestations do not establish encryption or cleartext. `carries` binds the
same information; encryption of another value cannot satisfy this boundary.
Sensitive/critical classifications and capability interpretations are approved
host premises. No successful attack is required by the definitions below. -/
namespace CWE

inductive DataLocation (Resource : Type u) (Channel : Type v) where
  | stored (resource : Resource)
  | transmitted (channel : Channel)
  deriving DecidableEq

structure DataHandling (Occurrence Information Carrier Resource Channel : Type) where
  inScope : Occurrence → Prop
  reached : Occurrence → Prop
  information : Occurrence → Information
  artifact : Occurrence → Option (Carrier × DataLocation Resource Channel)
  carries : Carrier → Information → Prop
  sensitive : Information → Prop
  critical : Information → Prop
  encryptedBefore : Occurrence → Carrier → DataLocation Resource Channel → Information → Prop
  cleartext : Carrier → Information → Prop
  cleartext_not_encrypted : ∀ occurrence carrier location information,
    cleartext carrier information → ¬ encryptedBefore occurrence carrier location information

abbrev DataHandling.Present (m : DataHandling Occurrence Information Carrier Resource Channel)
    (occurrence : Occurrence) (carrier : Carrier) (location : DataLocation Resource Channel) : Prop :=
  m.inScope occurrence ∧ m.reached occurrence ∧ m.artifact occurrence = some (carrier, location) ∧
    m.carries carrier (m.information occurrence)

abbrev DataHandling.Relevant (m : DataHandling Occurrence Information Carrier Resource Channel)
    (occurrence : Occurrence) : Prop :=
  m.sensitive (m.information occurrence) ∨ m.critical (m.information occurrence)

structure StorageControlSpheres (Occurrence Information Carrier Resource Channel Sphere : Type) where
  handling : DataHandling Occurrence Information Carrier Resource Channel
  productSphere : Occurrence → Sphere
  mightAccess : Sphere → Resource → Prop

structure DataDisclosure (Occurrence Information Carrier Resource Channel Actor : Type) where
  handling : DataHandling Occurrence Information Carrier Resource Channel
  authorized : Actor → Information → Prop
  canObserve : Actor → DataLocation Resource Channel → Carrier → Prop
  canRecover : Actor → Carrier → Information → Prop

structure CredentialProtection (Occurrence Information Carrier Resource Channel Actor : Type) where
  disclosure : DataDisclosure Occurrence Information Carrier Resource Channel Actor
  authenticationCredential : Information → Prop

structure LoginProtection (Occurrence Information Carrier Resource Channel Endpoint : Type) where
  handling : DataHandling Occurrence Information Carrier Resource Channel
  loginPage : Occurrence → Prop
  username : Occurrence → Information
  password : Occurrence → Information
  client : Occurrence → Endpoint
  server : Occurrence → Endpoint
  channelEndpoints : Channel → Option (Endpoint × Endpoint)
  adequate : Occurrence → Carrier → Channel → Information → Prop

end CWE
