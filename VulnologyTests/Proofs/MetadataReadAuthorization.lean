import Vulnology.CWE.MetadataReadAuthorization

namespace VulnologyTests.Proofs.MetadataReadAuthorization

theorem case_1230_to_285_unentitled_metadata_read_without_denial : (
open CWE CWE.DerivedInformation in ∀ {O R A I Actor : Type} {m : DerivedInformation O R A I Actor} {o : O}
      {gate : Authorization (O × Read R A I Actor)},
    SensitiveInformationThroughMetadata m o →
    (∀ read, read.exposed m o → gate.Applies (o, read) ∧ ¬ gate.access.intended (o, read) ∧
      gate.check (o, read) ≠ some false) →
    ∃ read, read.exposed m o ∧ ImproperAuthorization gate (o, read)
) :=
@CWE.DerivedInformation.unentitledMetadataReadWithoutDenial

theorem case_1230_and_285_inherited_entitlement_with_missing_check : (
open CWE CWE.DerivedInformation CWE.DerivedInformation.Examples in SensitiveInformationThroughMetadata publication () ∧
      ∃ read, read.exposed publication () ∧ ImproperAuthorization (gate true false none) ((), read)
) :=
@CWE.DerivedInformation.Examples.missingCheck

theorem case_1230_correct_denial_followed_by_delivery : (
open CWE CWE.DerivedInformation CWE.DerivedInformation.Examples in SensitiveInformationThroughMetadata publication () ∧
      ¬ ∃ read, read.exposed publication () ∧ ImproperAuthorization (gate true false (some false)) ((), read)
) :=
@CWE.DerivedInformation.Examples.correctDenial

theorem case_1230_separate_metadata_entitlement : (
open CWE CWE.DerivedInformation CWE.DerivedInformation.Examples in SensitiveInformationThroughMetadata publication () ∧
      ¬ ∃ read, read.exposed publication () ∧ ImproperAuthorization (gate true true (some true)) ((), read)
) :=
@CWE.DerivedInformation.Examples.separateMetadataPolicy

end VulnologyTests.Proofs.MetadataReadAuthorization
