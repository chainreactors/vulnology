import Vulnology.CWE.SystemDisclosureEvidence
import Vulnology.CWE.FileAccessModel

namespace CWE.DirectoryListing

def exposure (m : DirectoryListing O Resource Actor) (indexField : Resource → I → Prop)
    (sensitive : I → Prop) (authorization : Actor → I → Option Bool) :
    InformationExposure O (Resource × List Resource) I Actor where
  content := {
    inScope := fun o => ∃ directory actor entries, m.directory directory ∧ m.providedIndex o directory actor entries
    produced := fun o index => m.directory index.1 ∧ ∃ actor, m.providedIndex o index.1 actor index.2
    contains := fun index info => ∃ entry ∈ index.2, indexField entry info
    sensitive := sensitive }
  obtainable o index actor info := m.providedIndex o index.1 actor index.2 ∧ ∃ entry ∈ index.2, indexField entry info
  authorization := authorization

theorem listedSystemFieldCrossesAccessLevels :
    ∀ {O Resource Actor I S L : Type} {m : DirectoryListing O Resource Actor}
      {indexField : Resource → I → Prop} {sensitive : I → Prop} {authorization : Actor → I → Option Bool}
      {policy : SystemInformation O I Actor S L} {systemOf : Resource → S} {o : O},
    InformationExposureThroughDirectoryListing m o →
    (∀ directory actor entries, m.directory directory → m.providedIndex o directory actor entries →
      m.CompleteIndex directory entries → m.listingIntent actor directory = some false →
      ∃ entry ∈ entries, ∃ info, indexField entry info ∧ sensitive info ∧ authorization actor info = some false ∧
        policy.systemData o info (systemOf directory) ∧ policy.DifferentAccess o (systemOf directory) actor) →
    ExposureOfSensitiveSystemInformation (m.exposure indexField sensitive authorization) policy o := by
  intro O Resource Actor I S L m indexField sensitive authorization policy systemOf o listing bind
  obtain ⟨directory, actor, entries, kind, provided, complete, unintended⟩ := listing
  obtain ⟨entry, member, info, field, privateField, denied, data, levels⟩ := bind directory actor entries kind provided complete unintended
  have contains : ∃ r ∈ entries, indexField r info := ⟨entry, member, field⟩
  apply SystemInformation.of_observed_field (artifact := (directory, entries)) (actor := actor) (info := info)
  · exact ⟨⟨directory, actor, entries, kind, provided⟩, ⟨kind, actor, provided⟩, contains, privateField⟩
  · exact ⟨provided, contains⟩
  · exact denied
  · exact data
  · exact levels

namespace Examples

def listing (entries : List Nat) : DirectoryListing Unit Nat Bool where
  files := ⟨fun _ => True, fun _ _ _ => False, fun _ _ => none⟩
  directory directory := directory = 0
  directlyInside directory entry := directory = 0 ∧ entry ∈ entries
  providedIndex _ directory actor index := directory = 0 ∧ actor = false ∧ index = entries
  listingIntent _ _ := some false

def access : SystemInformation Unit Nat Bool Unit Bool where
  systemData _ field _ := field = 7
  product _ := true
  accessLevel _ _ actor := some actor

abbrev disclosure (entries : List Nat) (allowed : Bool) :=
  (listing entries).exposure (· = ·) (· = 7) (fun _ _ => some allowed)

theorem unintended (entries : List Nat) : InformationExposureThroughDirectoryListing (listing entries) () :=
  ⟨0, false, entries, rfl, ⟨rfl, rfl, rfl⟩, fun _ => ⟨fun h => ⟨rfl, h⟩, And.right⟩, rfl⟩

theorem listed :
    InformationExposureThroughDirectoryListing (listing [3, 7]) () ∧
      ExposureOfSensitiveSystemInformation (disclosure [3, 7] false) access () := by
  refine ⟨unintended _, listedSystemFieldCrossesAccessLevels (systemOf := fun _ => ()) (unintended _) ?_⟩
  rintro directory actor entries _ ⟨_, rfl, rfl⟩ _ _
  exact ⟨7, by decide, 7, rfl, rfl, rfl, rfl, false, true, rfl, rfl, by decide⟩

theorem noListedSystemField (entries : List Nat) (absent : 7 ∉ entries) :
    InformationExposureThroughDirectoryListing (listing entries) () ∧
      ¬ ExposureOfSensitiveSystemInformation (disclosure entries false) access () := by
  refine ⟨unintended _, ?_⟩
  rintro ⟨index, _, _, content, ⟨provided, _⟩, _⟩
  obtain ⟨entry, member, field⟩ := content.2.2.1
  exact absent (provided.2.2 ▸ field.trans content.2.2.2 ▸ member)

theorem authorizedField :
    InformationExposureThroughDirectoryListing (listing [3, 7]) () ∧
      ¬ ExposureOfSensitiveSystemInformation (disclosure [3, 7] true) access () := by
  refine ⟨unintended _, ?_⟩
  rintro ⟨_, _, _, _, _, denied, _⟩
  cases denied

end Examples
end CWE.DirectoryListing
