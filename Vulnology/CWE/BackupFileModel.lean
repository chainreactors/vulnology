import Vulnology.CWE.FileAccessModel

/-! CWE-530's literal description concerns a backup in an unauthorized
accessible directory or archive. Every relation, including independent intended
authority, is bound to one Observation: a frontend must interpret that value as
one actual boundary with its original policy, not an aggregate trace.

Backup origin is a general, independently established relation. It need not be
a full body copy. Container-kind evidence must denote the real resource kind;
an enum value alone does not establish directory or archive semantics. -/
namespace CWE

inductive BackupContainerKind where
  | directory | archive
  deriving DecidableEq

structure BackupPlacement (Observation Backup Origin Container Actor : Type) where
  backupOf : Observation → Backup → Origin → Prop
  containerKind : Observation → Container → BackupContainerKind → Prop
  storedIn : Observation → Backup → Container → Prop
  accessible : Observation → Container → Actor → Prop
  authorization : Observation → Actor → Container → Option Bool

abbrev BackupPlacement.containerPlacement (m : BackupPlacement O B Origin C A) : ContainerPlacement O B C A :=
  ⟨m.storedIn,m.accessible,m.authorization⟩

/-- One same-boundary witness. No sensitivity, extension, full-copy equality or
completed backup-content read is an admission condition. Only an explicit
negative decision in the independent original policy establishes denial. -/
def BackupPlacement.ExposedAt
    (m : BackupPlacement Observation Backup Origin Container Actor)
    (observation : Observation) (backup : Backup) (origin : Origin)
    (container : Container) (kind : BackupContainerKind) (actor : Actor) : Prop :=
  m.backupOf observation backup origin ∧
  m.containerKind observation container kind ∧
  m.containerPlacement.ExposedAt observation backup container actor

def ExposureOfBackupFile
    (m : BackupPlacement Observation Backup Origin Container Actor)
    (observation : Observation) : Prop :=
  ∃ backup origin container kind actor,
    m.ExposedAt observation backup origin container kind actor

/-- Actual content reading is a separate refinement of the same literal
witness. It does not assert sensitivity or independent file/information denial
merely because the container's intended access is denied. -/
structure BackupContentAccess (Observation Backup Origin Container Actor : Type) where
  placement : BackupPlacement Observation Backup Origin Container Actor
  contentRead : Observation → Backup → Actor → Prop

def ExposureOfBackupFileWithContentRead
    (m : BackupContentAccess Observation Backup Origin Container Actor)
    (observation : Observation) : Prop :=
  ∃ backup origin container kind actor,
    m.placement.ExposedAt observation backup origin container kind actor ∧
    m.contentRead observation backup actor

theorem backup_content_read_refines_literal
    {m : BackupContentAccess Observation Backup Origin Container Actor}
    {observation}
    (actual : ExposureOfBackupFileWithContentRead m observation) :
    ExposureOfBackupFile m.placement observation := by
  rcases actual with ⟨backup,origin,container,kind,actor,exposed,_⟩
  exact ⟨backup,origin,container,kind,actor,exposed⟩

theorem no_backup_origins_excludes_backup_exposure
    {m : BackupPlacement Observation Backup Origin Container Actor}
    {observation}
    (absent : ∀ backup origin, ¬ m.backupOf observation backup origin) :
    ¬ ExposureOfBackupFile m observation := by
  rintro ⟨backup,origin,_,_,_,source,_,_,_,_⟩
  exact absent backup origin source

theorem no_container_kind_excludes_backup_exposure
    {m : BackupPlacement Observation Backup Origin Container Actor}
    {observation}
    (absent : ∀ container kind, ¬ m.containerKind observation container kind) :
    ¬ ExposureOfBackupFile m observation := by
  rintro ⟨_,_,container,kind,_,_,actual,_,_,_⟩
  exact absent container kind actual

theorem no_placement_excludes_backup_exposure
    {m : BackupPlacement Observation Backup Origin Container Actor}
    {observation}
    (absent : ∀ backup container, ¬ m.storedIn observation backup container) :
    ¬ ExposureOfBackupFile m observation := by
  rintro ⟨backup,_,container,_,_,_,_,placed,_,_⟩
  exact absent backup container placed

theorem no_container_access_excludes_backup_exposure
    {m : BackupPlacement Observation Backup Origin Container Actor}
    {observation}
    (blocked : ∀ container actor, ¬ m.accessible observation container actor) :
    ¬ ExposureOfBackupFile m observation := by
  rintro ⟨_,_,container,_,actor,_,_,_,access,_⟩
  exact blocked container actor access

theorem approved_containers_exclude_backup_exposure
    {m : BackupPlacement Observation Backup Origin Container Actor}
    {observation}
    (approved : ∀ actor container,
      m.authorization observation actor container = some true) :
    ¬ ExposureOfBackupFile m observation := by
  rintro ⟨_,_,container,_,actor,_,_,_,_,denied⟩
  change m.authorization observation actor container = some false at denied
  rw [approved actor container] at denied
  contradiction

/-- Absence of a confirmed weakness is not evidence of actual accessibility or
approval. Frontends must separately retain the unknown inspection diagnostic. -/
theorem unknown_authority_excludes_confirmed_backup_exposure
    {m : BackupPlacement Observation Backup Origin Container Actor}
    {observation}
    (unknown : ∀ actor container,
      m.authorization observation actor container = none) :
    ¬ ExposureOfBackupFile m observation := by
  rintro ⟨_,_,container,_,actor,_,_,_,_,denied⟩
  change m.authorization observation actor container = some false at denied
  rw [unknown actor container] at denied
  contradiction

theorem no_content_reads_excludes_content_refinement
    {m : BackupContentAccess Observation Backup Origin Container Actor}
    {observation}
    (absent : ∀ backup actor, ¬ m.contentRead observation backup actor) :
    ¬ ExposureOfBackupFileWithContentRead m observation := by
  rintro ⟨backup,_,_,_,actor,_,actual⟩
  exact absent backup actor actual

/-- Taxonomy supplies no implication. The target is the very same observation
and actor, and all three hypotheses must align the same container with
its real file/directory kind, actual access and independent authorization.
For an archive, its file/directory representation needs explicit evidence too. -/
theorem backup_exposure_to_552_with_alignment
    {m : BackupPlacement Observation Backup Origin Container Actor}
    {files : FileAccess Observation Container Actor} {observation}
    (actual : ExposureOfBackupFile m observation)
    (kindAligned : ∀ container kind, m.containerKind observation container kind →
      files.fileOrDirectory container)
    (accessAligned : ∀ container actor, m.accessible observation container actor →
      files.accessible observation container actor)
    (authorityAligned : ∀ container actor,
      m.authorization observation actor container = some false →
      files.authorization actor container = some false) :
    FilesOrDirectoriesAccessibleToUnauthorizedActors files observation := by
  rcases actual with ⟨_,_,container,kind,actor,_,kindActual,placement⟩
  exact ContainerPlacement.to_552 (m := m.containerPlacement) placement (kindAligned container kind kindActual)
    (accessAligned container actor) (authorityAligned container actor)

end CWE
