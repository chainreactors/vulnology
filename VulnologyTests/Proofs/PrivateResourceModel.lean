import Vulnology.CWE.PrivateResourceModel

namespace VulnologyTests.Proofs.PrivateResourceModel

theorem case_403_to_402_refinement : (
open CWE in ∀
  {Occurrence Process Descriptor Resource IoOperation Actor : Type}
  {d : ChildDescriptorAvailability Occurrence Process Descriptor Resource IoOperation}
  {p : PrivateResourceAvailability Occurrence Actor Resource} {occurrence : Occurrence} (actor : Process → Actor),
  (∀ (parent child : Process) (descriptor : Descriptor) (resource : Resource),
      d.invokedChild occurrence parent child →
        d.retainedAndInherited occurrence parent child descriptor resource →
          d.sensitive occurrence descriptor resource → p.intendedOnlyProduct occurrence resource) →
    (∀ (parent child : Process), d.invokedChild occurrence parent child → p.untrusted occurrence (actor child)) →
      (∀ (child : Process) (descriptor : Descriptor) (resource : Resource) (operation : IoOperation),
          d.canIO occurrence child descriptor resource operation → p.available occurrence (actor child) resource) →
        ExposedSensitiveChildDescriptor d occurrence → TransmissionOfPrivateResources p occurrence
) :=
@CWE.exposedChildDescriptor_with_privateUntrustedAvailability_implies_402

end VulnologyTests.Proofs.PrivateResourceModel
