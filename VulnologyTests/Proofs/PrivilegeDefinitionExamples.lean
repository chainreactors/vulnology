import VulnologyExamples.PrivilegeDefinitionExamples

namespace VulnologyTests.Proofs.PrivilegeDefinitionExamples

theorem privilege_definition_sound : (
open CWE CWE.PrivilegePolicy CWE.PrivilegeDefinitionExamples in (definition repaired).Sound
) :=
CWE.PrivilegeDefinitionExamples.repaired_sound

theorem privilege_definition_repaired : (
open CWE CWE.PrivilegePolicy CWE.PrivilegeDefinitionExamples in ∀ actor, ¬ UnsafePrivilegeDefinition (definition repaired) actor
) :=
CWE.PrivilegeDefinitionExamples.repaired_excludes_unsafe

theorem privilege_chaining_repaired : (
open CWE CWE.PrivilegePolicy CWE.PrivilegeDefinitionExamples in ∀ actor, ¬ PrivilegeChaining (definition repaired) actor
) :=
CWE.PrivilegeDefinitionExamples.repaired_excludes_chaining

theorem privilege_definition_unsafe : (
open CWE CWE.PrivilegePolicy CWE.PrivilegeDefinitionExamples in UnsafePrivilegeDefinition (definition unsafeSingle) 0
) :=
CWE.PrivilegeDefinitionExamples.unsafe_single_right

theorem privilege_chaining_unsafe : (
open CWE CWE.PrivilegePolicy CWE.PrivilegeDefinitionExamples in PrivilegeChaining (definition unsafePair) 0
) :=
CWE.PrivilegeDefinitionExamples.unsafe_combination

theorem privilege_chaining_not_single : (
open CWE CWE.PrivilegePolicy CWE.PrivilegeDefinitionExamples in ∀ actor, ¬ UnsafePrivilegeDefinition (definition unsafePair) actor
) :=
CWE.PrivilegeDefinitionExamples.combination_not_single_privilege

theorem privilege_single_not_chain : (
open CWE CWE.PrivilegePolicy CWE.PrivilegeDefinitionExamples in ∀ actor, ¬ PrivilegeChaining (definition unsafeSingle) actor
) :=
CWE.PrivilegeDefinitionExamples.single_privilege_not_chaining

theorem privilege_not_combinable : (
open CWE CWE.PrivilegePolicy CWE.PrivilegeDefinitionExamples in ∀ run actor, ¬ PrivilegeChaining { definition run with combinable := fun _ _ _ => False } actor
) :=
CWE.PrivilegeDefinitionExamples.noncombinable_not_chaining

theorem privilege_not_proper_recipient : (
open CWE CWE.PrivilegePolicy CWE.PrivilegeDefinitionExamples in ∀ run actor, ¬ UnsafePrivilegeDefinition { definition run with properRecipient := fun _ _ => False } actor
) :=
CWE.PrivilegeDefinitionExamples.no_proper_recipient_not_267

theorem privilege_intended_dangerous_capability : (
open CWE CWE.PrivilegePolicy CWE.PrivilegeDefinitionExamples in ∀ run actor, ¬ UnsafePrivilegeDefinition { definition run with intended := fun _ _ _ => True } actor
) :=
CWE.PrivilegeDefinitionExamples.intended_unsafe_capability_not_267

theorem privilege_safe_unintended_capability : (
open CWE CWE.PrivilegePolicy CWE.PrivilegeDefinitionExamples in ∀ run actor, ¬ UnsafePrivilegeDefinition { definition run with safe := fun _ _ => True } actor
) :=
CWE.PrivilegeDefinitionExamples.safe_unintended_capability_not_267

theorem privilege_ambient_not_contribution : (
open CWE CWE.PrivilegePolicy CWE.PrivilegeDefinitionExamples in ∀ actor, ¬ UnsafePrivilegeDefinition { definition unsafeSingle with allows := fun _ _ _ => True } actor
) :=
CWE.PrivilegeDefinitionExamples.ambient_capability_not_privilege_contribution

theorem privilege_single_sufficient : (
open CWE CWE.PrivilegePolicy CWE.PrivilegeDefinitionExamples in ∀ actor, ¬ PrivilegeChaining { definition unsafeSingle with allows := fun _ _ _ => True } actor
) :=
CWE.PrivilegeDefinitionExamples.single_suffices_not_combination

end VulnologyTests.Proofs.PrivilegeDefinitionExamples
