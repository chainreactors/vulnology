/-! Fixed CWE 5.0: 402 concerns actual availability of a product-private
resource to an untrusted party. It requires neither information sensitivity nor
an I/O operation. 403 concerns an actual child invocation inheriting the same
sensitive descriptor/resource and thereby obtaining unauthorized I/O capability;
completed I/O and a particular fork/exec mechanism are not premises.

These contracts describe independently established relations. Concrete models
must bind them to admitted host policy and actual execution; unknown metadata
cannot be replaced with public, denied, closed or safe defaults. -/
namespace CWE

structure PrivateResourceAvailability (Occurrence Actor Resource : Type) where
  intendedOnlyProduct : Occurrence → Resource → Prop
  untrusted : Occurrence → Actor → Prop
  available : Occurrence → Actor → Resource → Prop

def TransmissionOfPrivateResources
    (m : PrivateResourceAvailability Occurrence Actor Resource)
    (occurrence : Occurrence) : Prop :=
  ∃ actor resource, m.intendedOnlyProduct occurrence resource ∧
    m.untrusted occurrence actor ∧ m.available occurrence actor resource

structure ChildDescriptorAvailability
    (Occurrence Process Descriptor Resource IoOperation : Type) where
  /-- An actual child/program invocation at this occurrence. A standing
  parent/child relation alone does not establish a new invocation. -/
  invokedChild : Occurrence → Process → Process → Prop
  /-- The descriptor remained open before that invocation and the resulting
  child holds the SAME original descriptor/resource, not just its number. -/
  retainedAndInherited : Occurrence → Process → Process → Descriptor → Resource → Prop
  sensitive : Occurrence → Descriptor → Resource → Prop
  canIO : Occurrence → Process → Descriptor → Resource → IoOperation → Prop
  /-- Intended authority is independent of effective descriptor capability.
  Unknown is not an explicit negative decision. -/
  intendedIO : Occurrence → Process → Resource → IoOperation → Option Bool

def ExposedSensitiveChildDescriptor
    (m : ChildDescriptorAvailability Occurrence Process Descriptor Resource IoOperation)
    (occurrence : Occurrence) : Prop :=
  ∃ parent child descriptor resource operation,
    m.invokedChild occurrence parent child ∧
    m.retainedAndInherited occurrence parent child descriptor resource ∧
    m.sensitive occurrence descriptor resource ∧
    m.canIO occurrence child descriptor resource operation ∧
    m.intendedIO occurrence child resource operation = some false

/-- The taxonomy edge supplies none of these alignments. The SAME inherited
resource must be product-private, its actual child recipient untrusted, and
the child's effective capability must make that resource available. -/
theorem exposedChildDescriptor_with_privateUntrustedAvailability_implies_402
    {d : ChildDescriptorAvailability Occurrence Process Descriptor Resource IoOperation}
    {p : PrivateResourceAvailability Occurrence Actor Resource}
    {occurrence : Occurrence} (actor : Process → Actor)
    (privateResource : ∀ parent child descriptor resource,
      d.invokedChild occurrence parent child →
      d.retainedAndInherited occurrence parent child descriptor resource →
      d.sensitive occurrence descriptor resource →
      p.intendedOnlyProduct occurrence resource)
    (untrustedChild : ∀ parent child,
      d.invokedChild occurrence parent child → p.untrusted occurrence (actor child))
    (availableCapability : ∀ child descriptor resource operation,
      d.canIO occurrence child descriptor resource operation →
      p.available occurrence (actor child) resource)
    (weakness : ExposedSensitiveChildDescriptor d occurrence) :
    TransmissionOfPrivateResources p occurrence := by
  obtain ⟨parent,child,descriptor,resource,operation,invoked,inherited,sensitive,capable,_⟩ := weakness
  exact ⟨actor child,resource,privateResource parent child descriptor resource invoked inherited sensitive,
    untrustedChild parent child invoked,availableCapability child descriptor resource operation capable⟩

theorem noPrivateResourceAvailability_excludes_402
    {m : PrivateResourceAvailability Occurrence Actor Resource} {occurrence}
    (restricted : ∀ actor resource, m.intendedOnlyProduct occurrence resource →
      m.untrusted occurrence actor → ¬ m.available occurrence actor resource) :
    ¬ TransmissionOfPrivateResources m occurrence := by
  rintro ⟨actor,resource,privateResource,untrusted,available⟩
  exact restricted actor resource privateResource untrusted available

theorem noChildInvocation_excludes_403
    {m : ChildDescriptorAvailability Occurrence Process Descriptor Resource IoOperation} {occurrence}
    (absent : ∀ parent child, ¬ m.invokedChild occurrence parent child) :
    ¬ ExposedSensitiveChildDescriptor m occurrence := by
  rintro ⟨parent,child,_,_,_,invoked,_⟩
  exact absent parent child invoked

theorem noSensitiveDescriptor_excludes_403
    {m : ChildDescriptorAvailability Occurrence Process Descriptor Resource IoOperation} {occurrence}
    (nonsensitive : ∀ descriptor resource, ¬ m.sensitive occurrence descriptor resource) :
    ¬ ExposedSensitiveChildDescriptor m occurrence := by
  rintro ⟨_,_,descriptor,resource,_,_,_,sensitive,_⟩
  exact nonsensitive descriptor resource sensitive

theorem noUnauthorizedDescriptorCapability_excludes_403
    {m : ChildDescriptorAvailability Occurrence Process Descriptor Resource IoOperation} {occurrence}
    (restricted : ∀ child descriptor resource operation,
      m.canIO occurrence child descriptor resource operation →
      m.intendedIO occurrence child resource operation ≠ some false) :
    ¬ ExposedSensitiveChildDescriptor m occurrence := by
  rintro ⟨_,child,descriptor,resource,operation,_,_,_,capable,denied⟩
  exact restricted child descriptor resource operation capable denied

end CWE
