import Vulnology.CWE.StorageMediumModel
import Vulnology.CWE.PasswordRequirementModel
import Vulnology.CWE.DataProtectionProtocol
import Vulnology.CWE.PasswordConfigurationBridges

/-! Finite approved interpretations over the original data-protection
operations. They are semantic boundary examples, not a Java/ASP.NET parser or
source certificate. All fixture metadata below is explicitly known. -/
namespace CWE.PasswordConfigurationExamples

open DataProtectionProtocol

def request (information : Nat) : Request :=
  { occurrence := 40, information, location := .stored 3
    sensitive := false, critical := false, credential := true
    productSphere := 1, sphereAccess := [], observable := [(9, .stored 3)]
    authorized := [], knownKeys := [], login := none
    sourceEndpoint := 0, targetEndpoint := 0, key := some 50
    sealAvailable := true, authenticatedPeer := true, tlsLabel := false }

def configuration (operation : Operation) (information : Nat) :
    PasswordConfiguration Unit Nat Carrier Nat Nat :=
  { passwords := {
      handling := handling operation (request information)
      password := fun value => value = information }
    configurationFile := fun _ resource => resource = 3 }

def exposure : PasswordConfigurationExposure Unit Nat Nat Nat :=
  { mightRead := fun _ actor resource => actor = 9 ∧ resource = 3
    knowsBefore := fun _ _ _ => False }

def noReader : PasswordConfigurationExposure Unit Nat Nat Nat :=
  { exposure with mightRead := fun _ _ _ => False }

def allKnown : PasswordConfigurationExposure Unit Nat Nat Nat :=
  { exposure with knowsBefore := fun _ _ _ => True }

def aspNet : PasswordConfigurationFrameworks Unit Nat :=
  { aspNet := fun _ resource => resource = 3, j2ee := fun _ _ => False }

def j2ee : PasswordConfigurationFrameworks Unit Nat :=
  { aspNet := fun _ _ => False, j2ee := fun _ resource => resource = 3 }

def genericJava : PasswordConfigurationFrameworks Unit Nat :=
  { aspNet := fun _ _ => False, j2ee := fun _ _ => False }

/-- The opaque identity 7 denotes the empty byte value; identity 0 does not.
A future source adapter must establish these exact bytes from actual input. -/
def byteValues : PasswordByteValues Nat :=
  ⟨fun value => if value = 7 then [] else [42]⟩

private theorem raw_configured (information : Nat) :
    (configuration raw information).ConfiguredAt () (.clear information) 3 :=
  ⟨rfl, ⟨trivial, trivial, rfl, rfl⟩, rfl⟩

private theorem raw_plaintext (information : Nat) :
    (configuration raw information).PlaintextAt () (.clear information) 3 :=
  ⟨raw_configured information, rfl, trivial⟩

private theorem sealed_configured (information : Nat) :
    (configuration repaired information).ConfiguredAt () (.idealSealed 50 information) 3 :=
  ⟨rfl, ⟨trivial, trivial, rfl, rfl⟩, rfl⟩

private theorem exposed_configuration (operation : Operation) (information : Nat) (carrier : Carrier)
    (configured : (configuration operation information).ConfiguredAt () carrier 3) :
    PasswordInConfigurationFile (configuration operation information) exposure () :=
  ⟨carrier, 3, 9, configured, ⟨rfl, rfl⟩, fun unknown => unknown⟩

private theorem no_reader_excludes (operation : Operation) (information : Nat) :
    ¬ PasswordInConfigurationFile (configuration operation information) noReader () := by
  apply knownToEveryPotentialReader_excludes_passwordInConfiguration
  intro _ _ _ _ readable
  exact False.elim readable

theorem potential_reader_without_read_execution :
    PasswordInConfigurationFile (configuration raw 0) exposure () :=
  exposed_configuration raw 0 (.clear 0) (raw_configured 0)

theorem every_potential_reader_already_knows :
    ¬ PasswordInConfigurationFile (configuration raw 0) allKnown () := by
  apply knownToEveryPotentialReader_excludes_passwordInConfiguration
  intro _ _ _ _ _
  trivial

theorem aspNet_actual_plaintext :
    AspNetPlaintextPasswordInConfiguration (configuration raw 0) aspNet () :=
  ⟨.clear 0, 3, raw_plaintext 0, rfl⟩

theorem j2ee_actual_plaintext :
    J2EEPlaintextPasswordInConfiguration (configuration raw 0) j2ee () :=
  ⟨.clear 0, 3, raw_plaintext 0, rfl⟩

theorem aspNet_does_not_require_a_potential_reader :
    AspNetPlaintextPasswordInConfiguration (configuration raw 0) aspNet () ∧
      ¬ PasswordInConfigurationFile (configuration raw 0) noReader () :=
  ⟨aspNet_actual_plaintext, no_reader_excludes raw 0⟩

theorem j2ee_does_not_require_a_potential_reader :
    J2EEPlaintextPasswordInConfiguration (configuration raw 0) j2ee () ∧
      ¬ PasswordInConfigurationFile (configuration raw 0) noReader () :=
  ⟨j2ee_actual_plaintext, no_reader_excludes raw 0⟩

private theorem actual_plaintext_has_ignorant_reader (operation : Operation) (information : Nat)
    (carrier : Carrier) (resource : Nat)
    (plaintext : (configuration operation information).PlaintextAt () carrier resource) :
    ∃ actor, exposure.mightRead () actor resource ∧
      ¬ exposure.knowsBefore () actor ((configuration operation information).passwords.handling.information ()) := by
  exact ⟨9, ⟨rfl, plaintext.1.2.2⟩, fun unknown => unknown⟩

theorem aspNet_with_an_explicit_reader_is_260 :
    PasswordInConfigurationFile (configuration raw 0) exposure () :=
  aspNetConfiguration_with_potential_reader_implies_passwordInConfiguration
    (actual_plaintext_has_ignorant_reader raw 0) aspNet_actual_plaintext

theorem j2ee_with_an_explicit_reader_is_260 :
    PasswordInConfigurationFile (configuration raw 0) exposure () :=
  j2eeConfiguration_with_potential_reader_implies_passwordInConfiguration
    (actual_plaintext_has_ignorant_reader raw 0) j2ee_actual_plaintext

theorem generic_java_is_not_j2ee :
    ¬ J2EEPlaintextPasswordInConfiguration (configuration raw 0) genericJava () := by
  rintro ⟨_, _, _, platform⟩
  exact platform

theorem generic_configuration_is_not_aspNet :
    ¬ AspNetPlaintextPasswordInConfiguration (configuration raw 0) genericJava () := by
  rintro ⟨_, _, _, platform⟩
  exact platform

theorem framework_role_for_another_file_is_insufficient :
    ¬ AspNetPlaintextPasswordInConfiguration (configuration raw 0)
      { aspNet := fun _ resource => resource = 4, j2ee := fun _ _ => False } () := by
  rintro ⟨carrier, resource, plaintext, platform⟩
  have configured : resource = 3 := plaintext.1.2.2
  change resource = 4 at platform
  rw [configured] at platform
  cases platform

theorem plaintext_variants_reuse_password_storage :
    PlaintextPasswordStorage (configuration raw 0).passwords () :=
  plaintextConfiguration_implies_plaintextPasswordStorage
    (aspNetConfiguration_implies_plaintextConfiguration aspNet_actual_plaintext)

theorem sealed_still_has_an_ignorant_potential_reader :
    PasswordInConfigurationFile (configuration repaired 0) exposure () :=
  exposed_configuration repaired 0 (.idealSealed 50 0) (sealed_configured 0)

private theorem sealed_not_plaintext (information : Nat) :
    ¬ PlaintextPasswordConfiguration (configuration repaired information) () := by
  rintro ⟨carrier, resource, configured, plaintext⟩
  have actual : some (.idealSealed 50 information, (DataLocation.stored 3 : DataLocation Nat Nat)) =
      some (carrier, .stored resource) := configured.2.1.2.2.1
  have sameCarrier : .idealSealed 50 information = carrier :=
    congrArg Prod.fst (Option.some.inj actual)
  rw [← sameCarrier] at plaintext
  exact plaintext.2

theorem sealed_excludes_both_plaintext_variants :
    ¬ AspNetPlaintextPasswordInConfiguration (configuration repaired 0) aspNet () ∧
      ¬ J2EEPlaintextPasswordInConfiguration (configuration repaired 0) j2ee () :=
  ⟨fun bad => sealed_not_plaintext 0 (aspNetConfiguration_implies_plaintextConfiguration bad),
   fun bad => sealed_not_plaintext 0 (j2eeConfiguration_implies_plaintextConfiguration bad)⟩

theorem sealed_configuration_is_not_insufficient_credentials :
    ¬ InsufficientlyProtectedCredentials (credentials repaired (request 0)) () := by
  apply noUnauthorizedRecovery_excludes_insufficientCredentialProtection
  intro carrier location actor present _ recovered
  have actual : some (.idealSealed 50 0, (DataLocation.stored 3 : DataLocation Nat Nat)) =
      some (carrier, location) := present.2.2.1
  have sameCarrier : .idealSealed 50 0 = carrier := congrArg Prod.fst (Option.some.inj actual)
  rw [← sameCarrier] at recovered
  exact False.elim (List.not_mem_nil recovered.2)

theorem configuration_potential_access_does_not_imply_credential_recovery :
    PasswordInConfigurationFile (configuration repaired 0) exposure () ∧
      ¬ InsufficientlyProtectedCredentials (credentials repaired (request 0)) () :=
  ⟨sealed_still_has_an_ignorant_potential_reader, sealed_configuration_is_not_insufficient_credentials⟩

theorem raw_configuration_with_explicit_recovery_is_522 :
    InsufficientlyProtectedCredentials (credentials raw (request 0)) () := by
  refine passwordInConfiguration_with_unauthorized_recovery_implies_insufficientCredentials
    (m := configuration raw 0) (exposure := exposure) rfl ⟨rfl, rfl⟩ ?_
    potential_reader_without_read_execution
  intro carrier resource actor configured readable _
  have sameResource : resource = 3 := configured.2.2
  have sameActor : actor = 9 := readable.1
  have actual : some (.clear 0, (DataLocation.stored 3 : DataLocation Nat Nat)) =
      some (carrier, .stored resource) := configured.2.1.2.2.1
  have sameCarrier : .clear 0 = carrier := congrArg Prod.fst (Option.some.inj actual)
  subst resource
  subst actor
  subst carrier
  refine ⟨?_, ?_, ?_⟩
  · exact List.not_mem_nil
  · exact ⟨List.mem_cons_self, rfl⟩
  · rfl

theorem empty_bytes_at_a_nonzero_identity :
    EmptyPasswordInConfigurationFile (configuration raw 7) byteValues () :=
  ⟨.clear 7, 3, raw_configured 7, by change byteValues.bytes 7 = []; simp [byteValues]⟩

theorem zero_identity_is_not_an_empty_password :
    ¬ EmptyPasswordInConfigurationFile (configuration raw 0) byteValues () := by
  apply nonemptyActualPassword_excludes_emptyConfigurationPassword
  simp [configuration, handling, request, byteValues]

theorem nonempty_whitespace_is_not_an_empty_password :
    ¬ EmptyPasswordInConfigurationFile (configuration raw 0) ⟨fun _ => [32]⟩ () := by
  apply nonemptyActualPassword_excludes_emptyConfigurationPassword
  intro empty
  cases empty

def noPassword : PasswordConfiguration Unit Nat Carrier Nat Nat :=
  { configuration raw 7 with passwords := {
      (configuration raw 7).passwords with password := fun _ => False } }

theorem known_absent_password_is_not_a_stored_empty_password :
    ¬ EmptyPasswordInConfigurationFile noPassword byteValues () := by
  rintro ⟨_, _, configured, _⟩
  exact configured.1

def notConfiguration : PasswordConfiguration Unit Nat Carrier Nat Nat :=
  { configuration raw 7 with configurationFile := fun _ _ => False }

theorem stored_nonconfiguration_excludes_all_four :
    ¬ PasswordInConfigurationFile notConfiguration exposure () ∧
      ¬ AspNetPlaintextPasswordInConfiguration notConfiguration aspNet () ∧
      ¬ J2EEPlaintextPasswordInConfiguration notConfiguration j2ee () ∧
      ¬ EmptyPasswordInConfigurationFile notConfiguration byteValues () := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨_, _, _, configured, _⟩
    exact configured.2.2
  · rintro ⟨_, _, ⟨configured, _⟩, _⟩
    exact configured.2.2
  · rintro ⟨_, _, ⟨configured, _⟩, _⟩
    exact configured.2.2
  · rintro ⟨_, _, configured, _⟩
    exact configured.2.2

/-- This chosen finite requirements interpretation permits every value while
requiring nonemptiness. It does not define universal password strength. -/
def weakRequirements : PasswordRequirements Unit (List Nat) :=
  { inScope := fun _ => True, reached := fun _ => True, required := fun _ => True
    eligible := fun _ _ => True, allows := fun _ _ => true
    strong := fun _ password => password ≠ [] }

theorem empty_configuration_with_accepted_requirements_is_521 :
    WeakPasswordRequirements weakRequirements () := by
  exact emptyConfiguration_with_effective_requirements_implies_weakRequirements
    ⟨trivial, trivial, trivial⟩ trivial rfl (fun nonempty => nonempty rfl)
    empty_bytes_at_a_nonzero_identity

theorem empty_configuration_alone_does_not_imply_weak_requirements :
    EmptyPasswordInConfigurationFile (configuration raw 7) byteValues () ∧
      ¬ WeakPasswordRequirements { weakRequirements with required := fun _ => False } () := by
  refine ⟨empty_bytes_at_a_nonzero_identity, ?_⟩
  intro bad
  exact bad.2.2.1

end CWE.PasswordConfigurationExamples
