import Vulnology.CWE.ControlSphereBridges

/-! Joint-tuple controls and optional bridge applications. These are semantic
models, not executable source mappings or automatic CWE classifications. -/
namespace CWE.ControlSphereExamples

def exposed : ControlSphereExposure Unit Unit Unit Unit Unit where
  provided := fun _ _ _ _ _ => True
  intended := fun _ _ _ _ _ => some false

def approved : ControlSphereExposure Unit Unit Unit Unit Unit where
  provided := fun _ _ _ _ _ => True
  intended := fun _ _ _ _ _ => some true

def unknown : ControlSphereExposure Unit Unit Unit Unit Unit where
  provided := fun _ _ _ _ _ => True
  intended := fun _ _ _ _ _ => none

def blocked : ControlSphereExposure Unit Unit Unit Unit Unit where
  provided := fun _ _ _ _ _ => False
  intended := fun _ _ _ _ _ => some false

theorem literal_exposure : ExposureOfResourceToWrongSphere exposed () :=
  actual_unintended_provision_is_668 (sphere := ()) (actor := ())
    (resource := ()) (behavior := ()) True.intro rfl

theorem approved_availability : approved.provided () () () () () ∧
    ¬ ExposureOfResourceToWrongSphere approved () := by
  exact ⟨True.intro,approved_actual_provision_excludes_668 (by intros; rfl)⟩

theorem unknown_is_not_confirmed_denial : unknown.provided () () () () () ∧
    unknown.intended () () () () () ≠ some true ∧
    ¬ ExposureOfResourceToWrongSphere unknown () := by
  exact ⟨True.intro,by decide,unknown_intent_excludes_confirmed_668 (by intros; rfl)⟩

theorem sphere_and_denial_without_provision_are_insufficient :
    ¬ ExposureOfResourceToWrongSphere blocked () :=
  no_actual_provision_excludes_668 (by intros; exact id)

/-- A legitimate actor can receive an unrelated, denied resource. There is no
globally-untrusted-actor premise in CWE-668. -/
def wrongObject : ControlSphereExposure Unit Unit Unit Bool Unit where
  provided := fun _ _ _ _ _ => True
  intended := fun _ _ _ resource _ => some (!resource)

theorem legitimate_actor_wrong_object :
    wrongObject.intended () () () false () = some true ∧
    ExposureOfResourceToWrongSphere wrongObject () := by
  exact ⟨rfl,actual_unintended_provision_is_668 (sphere := ()) (actor := ())
    (resource := true) (behavior := ()) True.intro rfl⟩

/-- false is read, true is write. An unavailable denied behavior does not
contaminate an available approved behavior on the very same object. -/
def readOnly : ControlSphereExposure Unit Unit Unit Unit Bool where
  provided := fun _ _ _ _ behavior => behavior = false
  intended := fun _ _ _ _ behavior => some (!behavior)

def readAndWrite : ControlSphereExposure Unit Unit Unit Unit Bool where
  provided := fun _ _ _ _ _ => True
  intended := readOnly.intended

theorem behavior_is_part_of_the_tuple :
    ¬ ExposureOfResourceToWrongSphere readOnly () ∧
    ExposureOfResourceToWrongSphere readAndWrite () := by
  constructor
  · apply approved_actual_provision_excludes_668
    intro _ _ _ behavior actual
    cases actual
    rfl
  · exact actual_unintended_provision_is_668 (sphere := ()) (actor := ())
      (resource := ()) (behavior := true) True.intro rfl

def overlapping : ControlSphereExposure Unit Bool Unit Unit Unit where
  provided := fun _ _ _ _ _ => True
  intended := fun _ sphere _ _ _ => some (!sphere)

theorem overlapping_spheres_are_allowed :
    overlapping.actors () false () ∧ overlapping.actors () true () ∧
    overlapping.intended () false () () () = some true ∧
    ExposureOfResourceToWrongSphere overlapping () := by
  exact ⟨⟨(),(),True.intro⟩,⟨(),(),True.intro⟩,rfl,
    actual_unintended_provision_is_668 (sphere := true) (actor := ())
      (resource := ()) (behavior := ()) True.intro rfl⟩

/-- The same reusable separation construction is instantiated independently
for every coordinate, including the original observation. -/
def separated (mark : Bool → Bool → Bool → Bool → Bool → Bool) :
    ControlSphereExposure Bool Bool Bool Bool Bool where
  provided := fun observation sphere actor resource behavior =>
    mark observation sphere actor resource behavior = false
  intended := fun observation sphere actor resource behavior =>
    if mark observation sphere actor resource behavior then some false else some true

theorem separated_has_no_exposure (mark : Bool → Bool → Bool → Bool → Bool → Bool)
    (observation : Bool) : ¬ ExposureOfResourceToWrongSphere (separated mark) observation := by
  apply approved_actual_provision_excludes_668
  intro sphere actor resource behavior actual
  change mark observation sphere actor resource behavior = false at actual
  change (if mark observation sphere actor resource behavior then some false else some true) = some true
  rw [actual]
  rfl

theorem observation_mismatch_is_insufficient :
    (separated (fun observation _ _ _ _ => observation)).provided false false false false false ∧
    (separated (fun observation _ _ _ _ => observation)).intended true false false false false = some false ∧
    ¬ ExposureOfResourceToWrongSphere (separated (fun observation _ _ _ _ => observation)) false :=
  ⟨rfl,rfl,separated_has_no_exposure _ _⟩

theorem sphere_mismatch_is_insufficient :
    (separated (fun _ sphere _ _ _ => sphere)).provided false false false false false ∧
    (separated (fun _ sphere _ _ _ => sphere)).intended false true false false false = some false ∧
    ¬ ExposureOfResourceToWrongSphere (separated (fun _ sphere _ _ _ => sphere)) false :=
  ⟨rfl,rfl,separated_has_no_exposure _ _⟩

theorem actor_mismatch_is_insufficient :
    (separated (fun _ _ actor _ _ => actor)).provided false false false false false ∧
    (separated (fun _ _ actor _ _ => actor)).intended false false true false false = some false ∧
    ¬ ExposureOfResourceToWrongSphere (separated (fun _ _ actor _ _ => actor)) false :=
  ⟨rfl,rfl,separated_has_no_exposure _ _⟩

theorem resource_mismatch_is_insufficient :
    (separated (fun _ _ _ resource _ => resource)).provided false false false false false ∧
    (separated (fun _ _ _ resource _ => resource)).intended false false false true false = some false ∧
    ¬ ExposureOfResourceToWrongSphere (separated (fun _ _ _ resource _ => resource)) false :=
  ⟨rfl,rfl,separated_has_no_exposure _ _⟩

theorem behavior_mismatch_is_insufficient :
    (separated (fun _ _ _ _ behavior => behavior)).provided false false false false false ∧
    (separated (fun _ _ _ _ behavior => behavior)).intended false false false false true = some false ∧
    ¬ ExposureOfResourceToWrongSphere (separated (fun _ _ _ _ behavior => behavior)) false :=
  ⟨rfl,rfl,separated_has_no_exposure _ _⟩

def jointOnly : ControlSphereExposure Unit Unit Bool Bool Bool where
  provided := fun _ _ actor resource behavior => actor = resource ∧ resource = behavior
  intended := fun _ _ actor resource behavior =>
    if actor = resource ∧ resource = behavior then some true else some false

theorem projections_cannot_be_recombined :
    jointOnly.actors () () false ∧ jointOnly.resources () () true ∧
    jointOnly.behaviors () () true ∧
    ¬ jointOnly.provided () () false true true ∧
    jointOnly.intended () () false true true = some false ∧
    ¬ ExposureOfResourceToWrongSphere jointOnly () := by
  refine ⟨⟨false,false,rfl,rfl⟩,⟨true,true,rfl,rfl⟩,⟨true,true,rfl,rfl⟩,?_,rfl,?_⟩
  · intro actual
    cases actual.1
  · apply approved_actual_provision_excludes_668
    intro sphere actor resource behavior actual
    change actor = resource ∧ resource = behavior at actual
    change (if actor = resource ∧ resource = behavior then some true else some false) = some true
    rw [if_pos actual]

def information : InformationExposure Unit Unit Unit Unit where
  content := ⟨(fun _ => True),(fun _ _ => True),(fun _ _ => True),(fun _ => True)⟩
  obtainable := fun _ _ _ _ => True
  authorization := fun _ _ => some false

def nonsensitive : InformationExposure Unit Unit Unit Unit :=
  { information with content := { information.content with sensitive := fun _ => False } }

def privateResource : PrivateResourceAvailability Unit Unit Unit where
  intendedOnlyProduct := fun _ _ => True
  untrusted := fun _ _ => True
  available := fun _ _ _ => True

def descriptors : ChildDescriptorAvailability Unit Unit Unit Unit Unit where
  invokedChild := fun _ _ _ => True
  retainedAndInherited := fun _ _ _ _ _ => True
  sensitive := fun _ _ _ => True
  canIO := fun _ _ _ _ _ => True
  intendedIO := fun _ _ _ _ => some false

def backups : BackupPlacement Unit Unit Unit Unit Unit where
  backupOf := fun _ _ _ => True
  containerKind := fun _ _ kind => kind = .directory
  storedIn := fun _ _ _ => True
  accessible := fun _ _ _ => True
  authorization := fun _ _ _ => some false

def files : FileAccess Unit Unit Unit where
  fileOrDirectory := fun _ => True
  accessible := fun _ _ _ => True
  authorization := fun _ _ => some false

def permissions : CriticalPermissions Unit Unit Unit Unit where
  assignment := ⟨(fun _ => True),(fun _ => True),(fun _ => ()),
    (fun _ => .runtime),(fun _ _ _ _ => False),(fun _ _ _ _ => True)⟩
  critical := fun _ => True
  readOrModify := fun _ => True

def noAssignment : CriticalPermissions Unit Unit Unit Unit :=
  { permissions with assignment := { permissions.assignment with occurred := fun _ => False } }

theorem information_source : ExposureOfSensitiveInformation information () :=
  ⟨(),(),(),⟨True.intro,True.intro,True.intro,True.intro⟩,True.intro,rfl⟩

theorem private_resource_source : TransmissionOfPrivateResources privateResource () :=
  ⟨(),(),True.intro,True.intro,True.intro⟩

theorem descriptor_source : ExposedSensitiveChildDescriptor descriptors () :=
  ⟨(),(),(),(),(),True.intro,True.intro,True.intro,True.intro,rfl⟩

theorem backup_source : ExposureOfBackupFile backups () :=
  ⟨(),(),(),.directory,(),True.intro,rfl,True.intro,True.intro,rfl⟩

theorem file_source : FilesOrDirectoriesAccessibleToUnauthorizedActors files () :=
  ⟨(),(),True.intro,True.intro,rfl⟩

theorem permission_source : IncorrectCriticalResourcePermissions permissions () :=
  ⟨True.intro,True.intro,True.intro,(),(),True.intro,True.intro,id⟩

theorem nonsensitive_exposure_does_not_imply_200 :
    ExposureOfResourceToWrongSphere exposed () ∧
    ¬ ExposureOfSensitiveInformation nonsensitive () := by
  refine ⟨literal_exposure,?_⟩
  rintro ⟨_,_,_,content,_,_⟩
  exact content.2.2.2

theorem configured_grant_does_not_imply_provision :
    IncorrectCriticalResourcePermissions permissions () ∧
    ¬ ExposureOfResourceToWrongSphere blocked () :=
  ⟨permission_source,sphere_and_denial_without_provision_are_insufficient⟩

theorem exposure_does_not_imply_assignment :
    ExposureOfResourceToWrongSphere exposed () ∧
    ¬ IncorrectCriticalResourcePermissions noAssignment () := by
  refine ⟨literal_exposure,?_⟩
  intro actual
  exact actual.2.1

theorem information_bridge : ExposureOfResourceToWrongSphere exposed () := by
  apply sensitive_information_to_wrong_sphere_with_alignment
    (information := information) (fun _ => ()) (fun _ => ())
  · intros; exact ⟨(),True.intro⟩
  · intros; rfl
  · exact information_source

theorem private_resource_bridge : ExposureOfResourceToWrongSphere exposed () := by
  apply private_resource_to_wrong_sphere_with_alignment (privateResource := privateResource)
  · intros; exact ⟨(),(),True.intro⟩
  · intros; rfl
  · exact private_resource_source

theorem descriptor_bridge : ExposureOfResourceToWrongSphere exposed () := by
  apply child_descriptor_to_wrong_sphere_with_alignment
    (descriptors := descriptors) (fun _ => ()) (fun _ => ())
  · intros; exact ⟨(),True.intro⟩
  · intros; rfl
  · exact descriptor_source

theorem backup_container_bridge : ExposureOfResourceToWrongSphere exposed () := by
  apply backup_container_to_wrong_sphere_with_alignment (backups := backups)
  · intros; exact ⟨(),(),True.intro⟩
  · intros; rfl
  · exact backup_source

theorem file_access_bridge : ExposureOfResourceToWrongSphere exposed () := by
  apply file_access_to_wrong_sphere_with_alignment (files := files)
  · intros; exact ⟨(),(),True.intro⟩
  · intros; rfl
  · exact file_source

theorem critical_permission_bridge : ExposureOfResourceToWrongSphere exposed () := by
  apply critical_permissions_to_wrong_sphere_with_alignment
    (permissions := permissions) (fun _ => ())
  · intros; exact ⟨(),True.intro⟩
  · intros; rfl
  · exact permission_source

/-- Even all six source weaknesses together and an actual embedding into the
same target do not supply the independently required target intent agreement. -/
theorem actual_embedding_does_not_supply_intent_alignment :
    ExposureOfSensitiveInformation information () ∧
    TransmissionOfPrivateResources privateResource () ∧
    ExposedSensitiveChildDescriptor descriptors () ∧
    ExposureOfBackupFile backups () ∧
    FilesOrDirectoriesAccessibleToUnauthorizedActors files () ∧
    IncorrectCriticalResourcePermissions permissions () ∧
    (∀ observation sphere actor resource behavior,
      approved.provided observation sphere actor resource behavior) ∧
    ¬ ExposureOfResourceToWrongSphere approved () :=
  ⟨information_source,private_resource_source,descriptor_source,backup_source,
    file_source,permission_source,by intros; exact True.intro,approved_availability.2⟩

end CWE.ControlSphereExamples
