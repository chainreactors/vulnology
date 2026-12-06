import Vulnology.CWE.CWE732CriticalResourcePermissions
import Vulnology.CWE.InformationExposure
import Vulnology.CWE.PrivateResourceModel
import Vulnology.CWE.FileAccessModel
import Vulnology.CWE.BackupFileModel
import Vulnology.CWE.ControlSphereModel

/-! Optional logical bridges. Taxonomy supplies none of the hypotheses.
Every bridge separates actual product-provision embedding from independent
intent agreement, at the identical observation and actual actor/target/behavior.
There is no resource classifier, inferred sphere or permission fallback. -/
namespace CWE

/-- Information is the source semantic resource. Any embedding into another
resource type and the obtainable behavior must be explicitly interpreted. -/
theorem sensitive_information_to_wrong_sphere_with_alignment
    {information : InformationExposure Observation Artifact Information Actor}
    {spheres : ControlSphereExposure Observation Sphere Actor Resource Behavior}
    {observation} (resource : Information → Resource) (behavior : Information → Behavior)
    (actualEmbedding : ∀ artifact item actor,
      information.content.SensitiveAt observation artifact item →
      information.obtainable observation artifact actor item →
      ∃ sphere, spheres.provided observation sphere actor (resource item) (behavior item))
    (intentAlignment : ∀ sphere actor item,
      spheres.provided observation sphere actor (resource item) (behavior item) →
      information.authorization actor item = some false →
      spheres.intended observation sphere actor (resource item) (behavior item) = some false)
    (actual : ExposureOfSensitiveInformation information observation) :
    ExposureOfResourceToWrongSphere spheres observation := by
  obtain ⟨artifact,item,actor,content,obtainable,denied⟩ := actual
  obtain ⟨sphere,provided⟩ := actualEmbedding artifact item actor content obtainable
  exact actual_unintended_provision_is_668 provided
    (intentAlignment sphere actor item provided denied)

theorem private_resource_to_wrong_sphere_with_alignment
    {privateResource : PrivateResourceAvailability Observation Actor Resource}
    {spheres : ControlSphereExposure Observation Sphere Actor Resource Behavior}
    {observation}
    (actualEmbedding : ∀ actor resource,
      privateResource.available observation actor resource →
      ∃ sphere behavior, spheres.provided observation sphere actor resource behavior)
    (intentAlignment : ∀ sphere actor resource behavior,
      privateResource.intendedOnlyProduct observation resource →
      privateResource.untrusted observation actor →
      spheres.provided observation sphere actor resource behavior →
      spheres.intended observation sphere actor resource behavior = some false)
    (actual : TransmissionOfPrivateResources privateResource observation) :
    ExposureOfResourceToWrongSphere spheres observation := by
  obtain ⟨actor,resource,onlyProduct,untrusted,available⟩ := actual
  obtain ⟨sphere,behavior,provided⟩ := actualEmbedding actor resource available
  exact actual_unintended_provision_is_668 provided
    (intentAlignment sphere actor resource behavior onlyProduct untrusted provided)

/-- The source's actual child invocation and inherited original resource
already guard its capability. Completed I/O and product-private intent are
unnecessary. Read/write behavior and executing-principal meaning stay explicit. -/
theorem child_descriptor_to_wrong_sphere_with_alignment
    {descriptors : ChildDescriptorAvailability Observation Process Descriptor Resource IoOperation}
    {spheres : ControlSphereExposure Observation Sphere Actor Resource Behavior}
    {observation} (actor : Process → Actor) (behavior : IoOperation → Behavior)
    (actualEmbedding : ∀ child descriptor resource operation,
      descriptors.canIO observation child descriptor resource operation →
      ∃ sphere, spheres.provided observation sphere (actor child) resource (behavior operation))
    (intentAlignment : ∀ sphere child resource operation,
      spheres.provided observation sphere (actor child) resource (behavior operation) →
      descriptors.intendedIO observation child resource operation = some false →
      spheres.intended observation sphere (actor child) resource (behavior operation) = some false)
    (actual : ExposedSensitiveChildDescriptor descriptors observation) :
    ExposureOfResourceToWrongSphere spheres observation := by
  obtain ⟨_,child,descriptor,resource,operation,_,_,_,capable,denied⟩ := actual
  obtain ⟨sphere,provided⟩ := actualEmbedding child descriptor resource operation capable
  exact actual_unintended_provision_is_668 provided
    (intentAlignment sphere child resource operation provided denied)

/-- The target is the exposed CONTAINER. Neither its backup's contents nor
sensitive information become available merely because the container is. -/
theorem backup_container_to_wrong_sphere_with_alignment
    {backups : BackupPlacement Observation Backup Origin Container Actor}
    {spheres : ControlSphereExposure Observation Sphere Actor Container Behavior}
    {observation}
    (actualEmbedding : ∀ container actor, backups.accessible observation container actor →
      ∃ sphere behavior, spheres.provided observation sphere actor container behavior)
    (intentAlignment : ∀ sphere actor container behavior,
      spheres.provided observation sphere actor container behavior →
      backups.authorization observation actor container = some false →
      spheres.intended observation sphere actor container behavior = some false)
    (actual : ExposureOfBackupFile backups observation) :
    ExposureOfResourceToWrongSphere spheres observation := by
  obtain ⟨_,_,container,_,actor,_,_,_,accessible,denied⟩ := actual
  obtain ⟨sphere,behavior,provided⟩ := actualEmbedding container actor accessible
  exact actual_unintended_provision_is_668 provided
    (intentAlignment sphere actor container behavior provided denied)

theorem file_access_to_wrong_sphere_with_alignment
    {files : FileAccess Observation Resource Actor}
    {spheres : ControlSphereExposure Observation Sphere Actor Resource Behavior}
    {observation}
    (actualEmbedding : ∀ resource actor, files.fileOrDirectory resource →
      files.accessible observation resource actor →
      ∃ sphere behavior, spheres.provided observation sphere actor resource behavior)
    (intentAlignment : ∀ sphere actor resource behavior,
      spheres.provided observation sphere actor resource behavior →
      files.authorization actor resource = some false →
      spheres.intended observation sphere actor resource behavior = some false)
    (actual : FilesOrDirectoriesAccessibleToUnauthorizedActors files observation) :
    ExposureOfResourceToWrongSphere spheres observation := by
  obtain ⟨resource,actor,kind,accessible,denied⟩ := actual
  obtain ⟨sphere,behavior,provided⟩ := actualEmbedding resource actor kind accessible
  exact actual_unintended_provision_is_668 provided
    (intentAlignment sphere actor resource behavior provided denied)

/-- Configured authority is not actual availability. The separate embedding
must establish real effective provision despite any path/search restrictions.
Assignment and exposure share this exact observation, target and action. -/
theorem critical_permissions_to_wrong_sphere_with_alignment
    {permissions : CriticalPermissions Observation Actor Resource Action}
    {spheres : ControlSphereExposure Observation Sphere Actor Resource Behavior}
    {observation} (behavior : Action → Behavior)
    (actualEmbedding : ∀ actor action,
      permissions.assignment.inScope observation → permissions.assignment.occurred observation →
      permissions.readOrModify action →
      permissions.assignment.actual observation actor (permissions.assignment.target observation) action →
      ∃ sphere, spheres.provided observation sphere actor
        (permissions.assignment.target observation) (behavior action))
    (intentAlignment : ∀ sphere actor action,
      spheres.provided observation sphere actor
        (permissions.assignment.target observation) (behavior action) →
      ¬ permissions.assignment.intended observation actor
        (permissions.assignment.target observation) action →
      spheres.intended observation sphere actor
        (permissions.assignment.target observation) (behavior action) = some false)
    (actual : IncorrectCriticalResourcePermissions permissions observation) :
    ExposureOfResourceToWrongSphere spheres observation := by
  obtain ⟨inScope,occurred,_,actor,action,readOrModify,granted,unintended⟩ := actual
  obtain ⟨sphere,provided⟩ := actualEmbedding actor action inScope occurred readOrModify granted
  exact actual_unintended_provision_is_668 provided
    (intentAlignment sphere actor action provided unintended)

end CWE
