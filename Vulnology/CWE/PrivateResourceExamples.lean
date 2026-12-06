import Vulnology.CWE.PrivateResourceModel

/-! Small semantic witnesses/countermodels, not a descriptor interpreter or
host execution claim. They add no registered CWE coverage. -/
namespace CWE.PrivateResourceExamples

inductive IoOperation where | read | write deriving DecidableEq

def privateAvailable : PrivateResourceAvailability Unit Bool Bool where
  intendedOnlyProduct := fun _ resource => resource = false
  untrusted := fun _ actor => actor = true
  available := fun _ actor resource => actor = true ∧ resource = false

def exposed : ChildDescriptorAvailability Unit Bool Bool Bool IoOperation where
  invokedChild := fun _ parent child => parent = false ∧ child = true
  retainedAndInherited := fun _ parent child descriptor resource =>
    parent = false ∧ child = true ∧ descriptor = false ∧ resource = false
  sensitive := fun _ descriptor resource => descriptor = false ∧ resource = false
  canIO := fun _ child descriptor resource operation =>
    child = true ∧ descriptor = false ∧ resource = false ∧ operation = .read
  intendedIO := fun _ child _ _ => if child then some false else some true

theorem private_available_is_402 : TransmissionOfPrivateResources privateAvailable () :=
  ⟨true,false,rfl,rfl,rfl,rfl⟩

theorem inherited_sensitive_capability_is_403 : ExposedSensitiveChildDescriptor exposed () :=
  ⟨false,true,false,false,.read,⟨rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,
    ⟨rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,rfl⟩

theorem same_private_resource_alignment_establishes_402 :
    TransmissionOfPrivateResources privateAvailable () :=
  exposedChildDescriptor_with_privateUntrustedAvailability_implies_402
    (d := exposed) (p := privateAvailable) id
    (fun _ _ _ _ _ _ sensitive => sensitive.2)
    (fun _ _ invoked => invoked.2)
    (fun _ _ _ _ capable => ⟨capable.1,capable.2.2.1⟩)
    inherited_sensitive_capability_is_403

/-- 402's resource availability has no operation or descriptor premise. -/
def noIO : ChildDescriptorAvailability Unit Bool Bool Bool IoOperation :=
  { exposed with canIO := fun _ _ _ _ _ => False }

theorem availability_without_any_IO_is_still_402 :
    TransmissionOfPrivateResources privateAvailable () ∧
    ¬ ExposedSensitiveChildDescriptor noIO () := by
  refine ⟨private_available_is_402,?_⟩
  rintro ⟨_,_,_,_,_,_,_,_,capable,_⟩
  exact capable

def nonsensitive : ChildDescriptorAvailability Unit Bool Bool Bool IoOperation :=
  { exposed with sensitive := fun _ _ _ => False }

theorem private_nonsensitive_resource_does_not_imply_403 :
    TransmissionOfPrivateResources privateAvailable () ∧
    ¬ ExposedSensitiveChildDescriptor nonsensitive () :=
  ⟨private_available_is_402,noSensitiveDescriptor_excludes_403 (fun _ _ => id)⟩

def notProductPrivate : PrivateResourceAvailability Unit Bool Bool :=
  { privateAvailable with intendedOnlyProduct := fun _ _ => False }

theorem unauthorized_descriptor_need_not_be_product_private :
    ExposedSensitiveChildDescriptor exposed () ∧
    ¬ TransmissionOfPrivateResources notProductPrivate () := by
  refine ⟨inherited_sensitive_capability_is_403,?_⟩
  rintro ⟨_,_,privateResource,_⟩
  exact privateResource

def trustedRecipient : PrivateResourceAvailability Unit Bool Bool :=
  { privateAvailable with untrusted := fun _ _ => False }

theorem unauthorized_descriptor_need_not_reach_an_untrusted_party :
    ExposedSensitiveChildDescriptor exposed () ∧
    ¬ TransmissionOfPrivateResources trustedRecipient () := by
  refine ⟨inherited_sensitive_capability_is_403,?_⟩
  rintro ⟨_,_,_,untrusted,_⟩
  exact untrusted

def authorized : ChildDescriptorAvailability Unit Bool Bool Bool IoOperation :=
  { exposed with intendedIO := fun _ _ _ _ => some true }

theorem inherited_sensitive_descriptor_can_be_authorized :
    ¬ ExposedSensitiveChildDescriptor authorized () := by
  apply noUnauthorizedDescriptorCapability_excludes_403
  intro _ _ _ _ _
  exact (by decide : (some true : Option Bool) ≠ some false)

def unknownAuthority : ChildDescriptorAvailability Unit Bool Bool Bool IoOperation :=
  { exposed with intendedIO := fun _ _ _ _ => none }

/-- Unknown is not a negative policy decision. This is no claim of successful
admission, safety, or a concrete execution with missing authority metadata. -/
theorem unknown_authority_does_not_supply_explicit_denial :
    ¬ ExposedSensitiveChildDescriptor unknownAuthority () := by
  apply noUnauthorizedDescriptorCapability_excludes_403
  intro _ _ _ _ _
  exact (by decide : (none : Option Bool) ≠ some false)

def writeOnly : ChildDescriptorAvailability Unit Bool Bool Bool IoOperation :=
  { exposed with canIO := fun _ child descriptor resource operation =>
    child = true ∧ descriptor = false ∧ resource = false ∧ operation = .write }

def completedIO (_occurrence : Unit) (_child _descriptor _resource : Bool)
    (_operation : IoOperation) : Prop := False

theorem write_capability_needs_no_completed_IO :
    ExposedSensitiveChildDescriptor writeOnly () ∧
    (∀ child descriptor resource operation, ¬ completedIO () child descriptor resource operation) :=
  ⟨⟨false,true,false,false,.write,⟨rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,
    ⟨rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,rfl⟩,fun _ _ _ _ => id⟩

def noInvocation : ChildDescriptorAvailability Unit Bool Bool Bool IoOperation :=
  { exposed with invokedChild := fun _ _ _ => False }

def standingChildRelation (parent child : Bool) : Prop := parent = false ∧ child = true

theorem standing_child_relation_does_not_create_an_invocation :
    standingChildRelation false true ∧ ¬ ExposedSensitiveChildDescriptor noInvocation () :=
  ⟨⟨rfl,rfl⟩,noChildInvocation_excludes_403 (fun _ _ => id)⟩

def wrongResource : ChildDescriptorAvailability Unit Bool Bool Bool IoOperation :=
  { exposed with canIO := fun _ child descriptor resource operation =>
    child = true ∧ descriptor = false ∧ resource = true ∧ operation = .read }

theorem another_resource_capability_is_not_the_inherited_resource :
    ¬ ExposedSensitiveChildDescriptor wrongResource () := by
  rintro ⟨_,_,_,resource,_,_,inherited,_,capable,_⟩
  have original : resource = false := inherited.2.2.2
  have other : resource = true := capable.2.2.1
  cases original
  cases other

def closedBeforeInvocation : ChildDescriptorAvailability Unit Bool Bool Bool IoOperation :=
  { exposed with
    retainedAndInherited := fun _ _ _ _ _ => False
    canIO := fun _ _ _ _ _ => False }

theorem invocation_alone_does_not_expose_a_closed_descriptor :
    ¬ ExposedSensitiveChildDescriptor closedBeforeInvocation () := by
  rintro ⟨_,_,_,_,_,_,inherited,_⟩
  exact inherited

/-- Each projection has a real availability witness, but the untrusted actor
can obtain only the public resource, not the product-private one. -/
def crossedAvailability : PrivateResourceAvailability Unit Bool Bool :=
  { privateAvailable with available := fun _ actor resource =>
      (actor = false ∧ resource = false) ∨ (actor = true ∧ resource = true) }

theorem separate_actor_and_resource_projections_cannot_create_402 :
    (∃ actor, crossedAvailability.available () actor false) ∧
    (∃ resource, crossedAvailability.available () true resource) ∧
    ¬ TransmissionOfPrivateResources crossedAvailability () := by
  refine ⟨⟨false,Or.inl ⟨rfl,rfl⟩⟩,⟨true,Or.inr ⟨rfl,rfl⟩⟩,?_⟩
  rintro ⟨actor,resource,privateResource,untrusted,available⟩
  change resource = false at privateResource
  change actor = true at untrusted
  subst resource
  subst actor
  rcases available with ⟨different,_⟩ | ⟨_,different⟩ <;> cases different

def differentOccurrences : PrivateResourceAvailability Bool Bool Bool where
  intendedOnlyProduct := fun occurrence resource => occurrence = false ∧ resource = false
  untrusted := fun occurrence actor => occurrence = true ∧ actor = true
  available := fun occurrence actor resource => occurrence = true ∧ actor = true ∧ resource = false

theorem earlier_product_intent_cannot_reinterpret_later_availability :
    differentOccurrences.intendedOnlyProduct false false ∧
    differentOccurrences.available true true false ∧
    (∀ occurrence, ¬ TransmissionOfPrivateResources differentOccurrences occurrence) := by
  refine ⟨⟨rfl,rfl⟩,⟨rfl,rfl,rfl⟩,?_⟩
  intro occurrence
  rintro ⟨_,_,privateResource,untrusted,_⟩
  rcases privateResource with ⟨rfl,_⟩
  cases untrusted.1

def wrongDescriptor : ChildDescriptorAvailability Unit Bool Bool Bool IoOperation :=
  { exposed with canIO := fun _ child descriptor resource operation =>
      child = true ∧ descriptor = true ∧ resource = false ∧ operation = .read }

theorem another_descriptor_capability_is_not_the_inherited_descriptor :
    wrongDescriptor.retainedAndInherited () false true false false ∧
    wrongDescriptor.canIO () true true false .read ∧
    ¬ ExposedSensitiveChildDescriptor wrongDescriptor () := by
  refine ⟨⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,?_⟩
  rintro ⟨_,_,descriptor,_,_,_,inherited,_,capable,_⟩
  have original : descriptor = false := inherited.2.2.1
  have other : descriptor = true := capable.2.1
  cases original
  cases other

end CWE.PrivateResourceExamples
