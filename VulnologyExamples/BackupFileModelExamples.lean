import Vulnology.CWE.BackupFileModel

/-! Small semantic countermodels, not filesystem/archive frontends. They test
which facts the generic contract may combine; no executable coverage is added. -/
namespace CWE.BackupFileModelExamples

def placement : BackupPlacement Unit Unit Unit Unit Unit where
  backupOf := fun _ _ _ => True
  containerKind := fun _ _ kind => kind = .directory
  storedIn := fun _ _ _ => True
  accessible := fun _ _ _ => True
  authorization := fun _ _ _ => some false

theorem literal_witness : ExposureOfBackupFile placement () := by
  exact ⟨(),(),(),.directory,(),trivial,rfl,trivial,trivial,rfl⟩

def unread : BackupContentAccess Unit Unit Unit Unit Unit where
  placement := placement
  contentRead := fun _ _ _ => False

theorem literal_does_not_require_content_read :
    ExposureOfBackupFile unread.placement () ∧
    ¬ ExposureOfBackupFileWithContentRead unread () := by
  exact ⟨literal_witness,no_content_reads_excludes_content_refinement
    (fun _ _ absent => absent)⟩

/-- A reversible value transformation is a possible backup relation, even
when the backup body differs. This is only an abstract semantic example. -/
def encoded : BackupPlacement Unit (List Nat) (List Nat) Unit Unit where
  backupOf := fun _ backup origin => backup = origin.map Nat.succ
  containerKind := fun _ _ kind => kind = .directory
  storedIn := fun _ backup _ => backup = [8,9]
  accessible := fun _ _ _ => True
  authorization := fun _ _ _ => some false

theorem body_equality_is_not_a_generic_premise :
    ExposureOfBackupFile encoded () ∧
    ([8,9] : List Nat) ≠ [7,8] ∧ ([8,9] : List Nat).map Nat.pred = [7,8] := by
  exact ⟨⟨[8,9],[7,8],(),.directory,(),rfl,rfl,rfl,trivial,rfl⟩,by decide,rfl⟩

def splitObservations : BackupPlacement Bool Unit Unit Unit Unit where
  backupOf := fun observation _ _ => observation = false
  containerKind := fun _ _ kind => kind = .directory
  storedIn := fun observation _ _ => observation = false
  accessible := fun observation _ _ => observation = true
  authorization := fun _ _ _ => some false

theorem trace_facts_exist_at_different_observations :
    splitObservations.backupOf false () () ∧
    splitObservations.storedIn false () () ∧
    splitObservations.accessible true () () ∧
    splitObservations.authorization true () () = some false := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem different_observations_cannot_be_joined :
    ∀ observation, ¬ ExposureOfBackupFile splitObservations observation := by
  intro observation
  rintro ⟨_,_,_,_,_,_,_,placed,access,_⟩
  cases observation <;> simp [splitObservations] at placed access

def changedAuthority : BackupPlacement Bool Unit Unit Unit Unit where
  backupOf := fun observation _ _ => observation = true
  containerKind := fun _ _ kind => kind = .directory
  storedIn := fun observation _ _ => observation = true
  accessible := fun observation _ _ => observation = true
  authorization := fun observation _ _ => if observation then some true else some false

theorem earlier_denial_and_later_access_are_distinct :
    changedAuthority.authorization false () () = some false ∧
    changedAuthority.accessible true () () ∧
    changedAuthority.authorization true () () = some true := by
  exact ⟨rfl,rfl,rfl⟩

theorem earlier_authority_cannot_be_reused_at_later_access :
    ∀ observation, ¬ ExposureOfBackupFile changedAuthority observation := by
  intro observation
  rintro ⟨_,_,_,_,_,_,_,placed,_,denied⟩
  cases observation <;> simp [changedAuthority] at placed denied

def splitContainers : BackupPlacement Unit Unit Unit Bool Unit where
  backupOf := fun _ _ _ => True
  containerKind := fun _ _ kind => kind = .directory
  storedIn := fun _ _ container => container = false
  accessible := fun _ container _ => container = true
  authorization := fun _ _ _ => some false

theorem unrelated_public_container_cannot_supply_access :
    ¬ ExposureOfBackupFile splitContainers () := by
  rintro ⟨_,_,container,_,_,_,_,placed,access,_⟩
  cases container <;> simp [splitContainers] at placed access

def noKind : BackupPlacement Unit Unit Unit Unit Unit :=
  {placement with containerKind := fun _ _ _ => False}

theorem archive_tag_alone_is_not_container_evidence :
    ¬ ExposureOfBackupFile noKind () := by
  exact no_container_kind_excludes_backup_exposure (fun _ _ absent => absent)

def unknownAuthority : BackupPlacement Unit Unit Unit Unit Unit :=
  {placement with authorization := fun _ _ _ => none}

theorem unknown_is_not_a_confirmed_denial :
    ¬ ExposureOfBackupFile unknownAuthority () := by
  exact unknown_authority_excludes_confirmed_backup_exposure (fun _ _ => rfl)

/-- Even with matching actual access/kind, independent target authority can
be different. The taxonomy edge cannot silently supply authority alignment. -/
def differentlyAuthorized : FileAccess Unit Unit Unit where
  fileOrDirectory := fun _ => True
  accessible := fun _ _ _ => True
  authorization := fun _ _ => some true

theorem literal_without_552_authority_alignment :
    ExposureOfBackupFile placement () ∧
    ¬ FilesOrDirectoriesAccessibleToUnauthorizedActors differentlyAuthorized () := by
  refine ⟨literal_witness,?_⟩
  rintro ⟨_,_,_,_,denied⟩
  simp [differentlyAuthorized] at denied

def aligned : FileAccess Unit Unit Unit where
  fileOrDirectory := fun _ => True
  accessible := fun _ _ _ => True
  authorization := fun _ _ => some false

theorem explicit_552_alignment_supplies_container_witness :
    FilesOrDirectoriesAccessibleToUnauthorizedActors aligned () := by
  exact backup_exposure_to_552_with_alignment literal_witness
    (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => rfl)

end CWE.BackupFileModelExamples
