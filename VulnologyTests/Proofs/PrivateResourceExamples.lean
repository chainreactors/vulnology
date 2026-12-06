import VulnologyExamples.PrivateResourceExamples

namespace VulnologyTests.Proofs.PrivateResourceExamples

theorem private_resource_private_available_is_402 : (
open CWE CWE.PrivateResourceExamples in TransmissionOfPrivateResources privateAvailable ()
) :=
CWE.PrivateResourceExamples.private_available_is_402

theorem private_resource_inherited_sensitive_capability_is_403 : (
open CWE CWE.PrivateResourceExamples in ExposedSensitiveChildDescriptor exposed ()
) :=
CWE.PrivateResourceExamples.inherited_sensitive_capability_is_403

theorem private_resource_same_private_resource_alignment_establishes_402 : (
open CWE CWE.PrivateResourceExamples in TransmissionOfPrivateResources privateAvailable ()
) :=
CWE.PrivateResourceExamples.same_private_resource_alignment_establishes_402

theorem private_resource_availability_without_any_IO_is_still_402 : (
open CWE CWE.PrivateResourceExamples in TransmissionOfPrivateResources privateAvailable () ∧
    ¬ ExposedSensitiveChildDescriptor noIO ()
) :=
CWE.PrivateResourceExamples.availability_without_any_IO_is_still_402

theorem private_resource_private_nonsensitive_resource_does_not_imply_403 : (
open CWE CWE.PrivateResourceExamples in TransmissionOfPrivateResources privateAvailable () ∧
    ¬ ExposedSensitiveChildDescriptor nonsensitive ()
) :=
CWE.PrivateResourceExamples.private_nonsensitive_resource_does_not_imply_403

theorem private_resource_unauthorized_descriptor_need_not_be_product_private : (
open CWE CWE.PrivateResourceExamples in ExposedSensitiveChildDescriptor exposed () ∧
    ¬ TransmissionOfPrivateResources notProductPrivate ()
) :=
CWE.PrivateResourceExamples.unauthorized_descriptor_need_not_be_product_private

theorem private_resource_unauthorized_descriptor_need_not_reach_an_untrusted_party : (
open CWE CWE.PrivateResourceExamples in ExposedSensitiveChildDescriptor exposed () ∧
    ¬ TransmissionOfPrivateResources trustedRecipient ()
) :=
CWE.PrivateResourceExamples.unauthorized_descriptor_need_not_reach_an_untrusted_party

theorem private_resource_inherited_sensitive_descriptor_can_be_authorized : (
open CWE CWE.PrivateResourceExamples in ¬ ExposedSensitiveChildDescriptor authorized ()
) :=
CWE.PrivateResourceExamples.inherited_sensitive_descriptor_can_be_authorized

theorem private_resource_unknown_authority_does_not_supply_explicit_denial : (
open CWE CWE.PrivateResourceExamples in ¬ ExposedSensitiveChildDescriptor unknownAuthority ()
) :=
CWE.PrivateResourceExamples.unknown_authority_does_not_supply_explicit_denial

theorem private_resource_write_capability_needs_no_completed_IO : (
open CWE CWE.PrivateResourceExamples in ExposedSensitiveChildDescriptor writeOnly () ∧
    (∀ child descriptor resource operation, ¬ completedIO () child descriptor resource operation)
) :=
CWE.PrivateResourceExamples.write_capability_needs_no_completed_IO

theorem private_resource_standing_child_relation_does_not_create_an_invocation : (
open CWE CWE.PrivateResourceExamples in standingChildRelation false true ∧ ¬ ExposedSensitiveChildDescriptor noInvocation ()
) :=
CWE.PrivateResourceExamples.standing_child_relation_does_not_create_an_invocation

theorem private_resource_another_resource_capability_is_not_the_inherited_resource : (
open CWE CWE.PrivateResourceExamples in ¬ ExposedSensitiveChildDescriptor wrongResource ()
) :=
CWE.PrivateResourceExamples.another_resource_capability_is_not_the_inherited_resource

theorem private_resource_invocation_alone_does_not_expose_a_closed_descriptor : (
open CWE CWE.PrivateResourceExamples in ¬ ExposedSensitiveChildDescriptor closedBeforeInvocation ()
) :=
CWE.PrivateResourceExamples.invocation_alone_does_not_expose_a_closed_descriptor

theorem private_resource_separate_actor_and_resource_projections_cannot_create_402 : (
open CWE CWE.PrivateResourceExamples in (∃ actor, crossedAvailability.available () actor false) ∧ (∃ resource, crossedAvailability.available () true resource) ∧ ¬ TransmissionOfPrivateResources crossedAvailability ()
) :=
CWE.PrivateResourceExamples.separate_actor_and_resource_projections_cannot_create_402

theorem private_resource_earlier_product_intent_cannot_reinterpret_later_availability : (
open CWE CWE.PrivateResourceExamples in differentOccurrences.intendedOnlyProduct false false ∧ differentOccurrences.available true true false ∧ (∀ occurrence, ¬ TransmissionOfPrivateResources differentOccurrences occurrence)
) :=
CWE.PrivateResourceExamples.earlier_product_intent_cannot_reinterpret_later_availability

theorem private_resource_another_descriptor_capability_is_not_the_inherited_descriptor : (
open CWE CWE.PrivateResourceExamples in wrongDescriptor.retainedAndInherited () false true false false ∧ wrongDescriptor.canIO () true true false .read ∧ ¬ ExposedSensitiveChildDescriptor wrongDescriptor ()
) :=
CWE.PrivateResourceExamples.another_descriptor_capability_is_not_the_inherited_descriptor

end VulnologyTests.Proofs.PrivateResourceExamples
