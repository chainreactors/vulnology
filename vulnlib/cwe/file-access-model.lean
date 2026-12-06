/-! File/container authorization and directory-index publication intent are
independent. Neither definition adds a sensitive-information requirement.
The official taxonomy alone supplies no logical implication. -/
namespace CWE

structure FileAccess (Run Resource Actor : Type) where
  fileOrDirectory : Resource → Prop
  accessible : Run → Resource → Actor → Prop
  authorization : Actor → Resource → Option Bool

/-- CWE-552: actual access and explicit denial concern the same resource/actor. -/
abbrev FilesOrDirectoriesAccessibleToUnauthorizedActors
    (m : FileAccess Run Resource Actor) (run : Run) : Prop :=
  ∃ resource actor, m.fileOrDirectory resource ∧ m.accessible run resource actor ∧
    m.authorization actor resource = some false

/-- Placement and container authority are measured at the same observation. -/
structure ContainerPlacement (Observation Item Container Actor : Type) where
  storedIn : Observation → Item → Container → Prop
  accessible : Observation → Container → Actor → Prop
  authorization : Observation → Actor → Container → Option Bool

abbrev ContainerPlacement.ExposedAt (m : ContainerPlacement O I C A) (o : O) (i : I) (c : C) (a : A) : Prop :=
  m.storedIn o i c ∧ m.accessible o c a ∧ m.authorization o a c = some false

theorem ContainerPlacement.to_552 {m : ContainerPlacement O I C A} {o i c a}
    (actual : m.ExposedAt o i c a) {files : FileAccess O C A} (kind : files.fileOrDirectory c)
    (access : m.accessible o c a → files.accessible o c a)
    (authority : m.authorization o a c = some false → files.authorization a c = some false) :
    FilesOrDirectoriesAccessibleToUnauthorizedActors files o :=
  ⟨c,a,kind,access actual.2.1,authority actual.2.2⟩

structure DirectoryListing (Run Resource Actor : Type) where
  files : FileAccess Run Resource Actor
  directory : Resource → Prop
  directlyInside : Resource → Resource → Prop
  providedIndex : Run → Resource → Actor → List Resource → Prop
  listingIntent : Actor → Resource → Option Bool

def DirectoryListing.CompleteIndex
    (m : DirectoryListing Run Resource Actor) (directory : Resource)
    (resources : List Resource) : Prop :=
  ∀ resource, resource ∈ resources ↔ m.directlyInside directory resource

/-- CWE-548: an actual full resource index is supplied contrary to independent
listing intent. Access to a container does not approve directory indexing. -/
abbrev InformationExposureThroughDirectoryListing
    (m : DirectoryListing Run Resource Actor) (run : Run) : Prop :=
  ∃ directory actor resources, m.directory directory ∧
    m.providedIndex run directory actor resources ∧ m.CompleteIndex directory resources ∧
    m.listingIntent actor directory = some false

theorem denied_index_with_container_alignment_is_unauthorized_access
    {m : DirectoryListing Run Resource Actor} {run}
    (weakness : InformationExposureThroughDirectoryListing m run)
    (actualAccess : ∀ directory actor resources, m.directory directory →
      m.providedIndex run directory actor resources →
      m.files.fileOrDirectory directory ∧ m.files.accessible run directory actor)
    (alignment : ∀ directory actor resources,
      m.providedIndex run directory actor resources →
      m.listingIntent actor directory = some false →
      m.files.authorization actor directory = some false) :
    FilesOrDirectoriesAccessibleToUnauthorizedActors m.files run := by
  rcases weakness with ⟨directory,actor,resources,kind,provided,_,denied⟩
  rcases actualAccess directory actor resources kind provided with ⟨file,access⟩
  exact ⟨directory,actor,file,access,alignment directory actor resources provided denied⟩

end CWE
