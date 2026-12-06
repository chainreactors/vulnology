import Vulnology.CWE.ListingSystemDisclosure

namespace VulnologyTests.Proofs.ListingSystemDisclosure

theorem case_548_to_497_policy_on_the_listed_entry_field : (
open CWE CWE.DirectoryListing in ∀ {O Resource Actor I S L : Type} {m : DirectoryListing O Resource Actor}
      {indexField : Resource → I → Prop} {sensitive : I → Prop} {authorization : Actor → I → Option Bool}
      {policy : SystemInformation O I Actor S L} {systemOf : Resource → S} {o : O},
    InformationExposureThroughDirectoryListing m o →
    (∀ directory actor entries, m.directory directory → m.providedIndex o directory actor entries →
      m.CompleteIndex directory entries → m.listingIntent actor directory = some false →
      ∃ entry ∈ entries, ∃ info, indexField entry info ∧ sensitive info ∧ authorization actor info = some false ∧
        policy.systemData o info (systemOf directory) ∧ policy.DifferentAccess o (systemOf directory) actor) →
    ExposureOfSensitiveSystemInformation (m.exposure indexField sensitive authorization) policy o
) :=
@CWE.DirectoryListing.listedSystemFieldCrossesAccessLevels

theorem case_548_and_497_denied_sensitive_index_entry : (
open CWE CWE.DirectoryListing CWE.DirectoryListing.Examples in InformationExposureThroughDirectoryListing (listing [3, 7]) () ∧
      ExposureOfSensitiveSystemInformation (disclosure [3, 7] false) access ()
) :=
@CWE.DirectoryListing.Examples.listed

theorem case_548_empty_complete_index : (
open CWE CWE.DirectoryListing CWE.DirectoryListing.Examples in InformationExposureThroughDirectoryListing (listing []) () ∧ ¬ ExposureOfSensitiveSystemInformation (disclosure [] false) access ()
) :=
CWE.DirectoryListing.Examples.noListedSystemField [] (by decide)

theorem case_548_ordinary_index_entries : (
open CWE CWE.DirectoryListing CWE.DirectoryListing.Examples in InformationExposureThroughDirectoryListing (listing [3, 4]) () ∧ ¬ ExposureOfSensitiveSystemInformation (disclosure [3, 4] false) access ()
) :=
CWE.DirectoryListing.Examples.noListedSystemField [3, 4] (by decide)

theorem case_548_listed_field_approved_for_recipient : (
open CWE CWE.DirectoryListing CWE.DirectoryListing.Examples in InformationExposureThroughDirectoryListing (listing [3, 7]) () ∧
      ¬ ExposureOfSensitiveSystemInformation (disclosure [3, 7] true) access ()
) :=
@CWE.DirectoryListing.Examples.authorizedField

end VulnologyTests.Proofs.ListingSystemDisclosure
