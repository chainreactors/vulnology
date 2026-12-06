import Vulnology.CWE.ControlSphereBridges

namespace VulnologyTests.Proofs.ControlSphereBridges

theorem case_200_to_668_refinement : (
open CWE in ∀
  {Observation Artifact Information Actor Sphere Resource Behavior : Type}
  {information : InformationExposure Observation Artifact Information Actor}
  {spheres : ControlSphereExposure Observation Sphere Actor Resource Behavior} {observation : Observation}
  (resource : Information → Resource) (behavior : Information → Behavior),
  (∀ (artifact : Artifact) (item : Information) (actor : Actor),
      information.content.SensitiveAt observation artifact item →
        information.obtainable observation artifact actor item →
          ∃ sphere, spheres.provided observation sphere actor (resource item) (behavior item)) →
    (∀ (sphere : Sphere) (actor : Actor) (item : Information),
        spheres.provided observation sphere actor (resource item) (behavior item) →
          information.authorization actor item = Option.some Bool.false →
            spheres.intended observation sphere actor (resource item) (behavior item) = Option.some Bool.false) →
      ExposureOfSensitiveInformation information observation →
        ExposureOfResourceToWrongSphere spheres observation
) :=
@CWE.sensitive_information_to_wrong_sphere_with_alignment

theorem case_732_to_668_refinement : (
open CWE in ∀ {Observation Actor Resource : Type} {Action : Type}
  {Sphere Behavior : Type} {permissions : CriticalPermissions Observation Actor Resource Action}
  {spheres : ControlSphereExposure Observation Sphere Actor Resource Behavior} {observation : Observation}
  (behavior : Action → Behavior),
  (∀ (actor : Actor) (action : Action),
      permissions.assignment.inScope observation →
        permissions.assignment.occurred observation →
          permissions.readOrModify action →
            permissions.assignment.actual observation actor (permissions.assignment.target observation) action →
              ∃ sphere,
                spheres.provided observation sphere actor (permissions.assignment.target observation)
                  (behavior action)) →
    (∀ (sphere : Sphere) (actor : Actor) (action : Action),
        spheres.provided observation sphere actor (permissions.assignment.target observation) (behavior action) →
          ¬permissions.assignment.intended observation actor (permissions.assignment.target observation) action →
            spheres.intended observation sphere actor (permissions.assignment.target observation) (behavior action) =
              Option.some Bool.false) →
      IncorrectCriticalResourcePermissions permissions observation →
        ExposureOfResourceToWrongSphere spheres observation
) :=
@CWE.critical_permissions_to_wrong_sphere_with_alignment

theorem case_552_to_668_refinement : (
open CWE in ∀ {Observation Resource Actor Sphere Behavior : Type}
  {files : FileAccess Observation Resource Actor}
  {spheres : ControlSphereExposure Observation Sphere Actor Resource Behavior} {observation : Observation},
  (∀ (resource : Resource) (actor : Actor),
      files.fileOrDirectory resource →
        files.accessible observation resource actor →
          ∃ sphere behavior, spheres.provided observation sphere actor resource behavior) →
    (∀ (sphere : Sphere) (actor : Actor) (resource : Resource) (behavior : Behavior),
        spheres.provided observation sphere actor resource behavior →
          files.authorization actor resource = Option.some Bool.false →
            spheres.intended observation sphere actor resource behavior = Option.some Bool.false) →
      FilesOrDirectoriesAccessibleToUnauthorizedActors files observation →
        ExposureOfResourceToWrongSphere spheres observation
) :=
@CWE.file_access_to_wrong_sphere_with_alignment

theorem case_402_to_668_refinement : (
open CWE in ∀ {Observation Actor Resource Sphere Behavior : Type}
  {privateResource : PrivateResourceAvailability Observation Actor Resource}
  {spheres : ControlSphereExposure Observation Sphere Actor Resource Behavior} {observation : Observation},
  (∀ (actor : Actor) (resource : Resource),
      privateResource.available observation actor resource →
        ∃ sphere behavior, spheres.provided observation sphere actor resource behavior) →
    (∀ (sphere : Sphere) (actor : Actor) (resource : Resource) (behavior : Behavior),
        privateResource.intendedOnlyProduct observation resource →
          privateResource.untrusted observation actor →
            spheres.provided observation sphere actor resource behavior →
              spheres.intended observation sphere actor resource behavior = Option.some Bool.false) →
      TransmissionOfPrivateResources privateResource observation →
        ExposureOfResourceToWrongSphere spheres observation
) :=
@CWE.private_resource_to_wrong_sphere_with_alignment

end VulnologyTests.Proofs.ControlSphereBridges
