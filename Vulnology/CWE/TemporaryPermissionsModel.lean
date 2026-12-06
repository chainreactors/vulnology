import Vulnology.CWE.PermissionAssignment
import Vulnology.CWE.TemporaryFileExposure

/-! Permission-setting/control occurrences and actual temporary acquisition are
separate evidence. Resources may include concrete store versions; an eventual
filesystem interpretation must bind every field to the same actual snapshot. -/
namespace CWE.TemporaryPermissions

structure TemporaryFilePermissions (Event : Type u) (Actor : Type v)
    (Resource : Type w) (Action : Type x) where
  assignment : PermissionAssignment Event Actor Resource Action
  temporaryFile : Event → Resource → Prop
  acquired : Event → Resource → Prop
  fileRelevantAction : Action → Prop

/-- CWE-378's configured-grant view. No completed hostile access or information
sensitivity is required; the grant concerns this actual acquired temporary file. -/
abbrev TemporaryFilePermissions.InsecureGrant
    (model : TemporaryFilePermissions Event Actor Resource Action)
    (event : Event) (actor : Actor) (action : Action) : Prop :=
  model.assignment.inScope event ∧ model.assignment.occurred event ∧
    model.temporaryFile event (model.assignment.target event) ∧
    model.acquired event (model.assignment.target event) ∧
    model.fileRelevantAction action ∧ model.assignment.UnintendedGrant event actor action

abbrev InsecureTemporaryFilePermissions
    (model : TemporaryFilePermissions Event Actor Resource Action) (event : Event) : Prop :=
  ∃ actor action, model.InsecureGrant event actor action

/-- Extra effective-access evidence refines the same configured-grant witness.
It cannot be supplied by another actor, action, target or occurrence. -/
abbrev EffectivelyAccessibleTemporaryFilePermissions
    (model : TemporaryFilePermissions Event Actor Resource Action)
    (effectiveAccess : Event → Actor → Resource → Action → Prop) (event : Event) : Prop :=
  ∃ actor action, model.InsecureGrant event actor action ∧
    effectiveAccess event actor (model.assignment.target event) action

/- The assignment targets the directory and supplies configured directory
authority. Target-file exposure intent is independent: an intended directory
grant never by itself approves disclosing a particular temporary filename. -/
structure TemporaryDirectoryPermissions (Event : Type u) (Actor : Type v)
    (Resource : Type w) (DirectoryAction : Type x) (AccessAction : Type y) where
  control : PermissionAssignment Event Actor Resource DirectoryAction
  file : Event → Resource
  temporaryFile : Event → Resource → Prop
  createdIn : Event → Resource → Resource → Prop
  directoryEnables : Event → Actor → Resource → Resource → DirectoryAction →
    TemporaryFileExposure AccessAction → Prop
  exposureIntent : Event → Actor → Resource → TemporaryFileExposure AccessAction → Option Bool

/-- CWE-379: an actual directory grant enables discovery or effective access of
the same newly created temporary file, contrary to explicit independent intent.
`directoryEnables` must represent complete relevant access conditions; directory
write alone is not target-file write, and existence exposure is not a file read. -/
abbrev TemporaryDirectoryPermissions.InsecureExposure
    (model : TemporaryDirectoryPermissions Event Actor Resource DirectoryAction AccessAction)
    (event : Event) (actor : Actor) (action : DirectoryAction)
    (exposure : TemporaryFileExposure AccessAction) : Prop :=
  model.control.inScope event ∧ model.control.occurred event ∧
    model.temporaryFile event (model.file event) ∧
    model.createdIn event (model.file event) (model.control.target event) ∧
    model.control.actual event actor (model.control.target event) action ∧
    model.directoryEnables event actor (model.control.target event) (model.file event) action exposure ∧
    model.exposureIntent event actor (model.file event) exposure = some false

abbrev InsecureTemporaryDirectoryPermissions
    (model : TemporaryDirectoryPermissions Event Actor Resource DirectoryAction AccessAction)
    (event : Event) : Prop :=
  ∃ actor action exposure, model.InsecureExposure event actor action exposure

end CWE.TemporaryPermissions
