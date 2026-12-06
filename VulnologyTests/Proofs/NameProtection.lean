import Vulnology.CWE.NameProtection

namespace VulnologyTests.Proofs.NameProtection

theorem name_parent_bypass : (
open CWE CWE.NameProtectionExamples in ParentCancellationBypass vulnerable "fake/../protected/secret"
) :=
CWE.NameProtectionExamples.parent_cancellation_bypasses

theorem name_parent_alias_bypass : (
open CWE CWE.NameProtectionExamples in AliasProtectionBypass vulnerable.protection "fake/../protected/secret"
) :=
CWE.NameProtectionExamples.parent_cancellation_lifts

theorem name_parent_incorrect_resolution : (
open CWE CWE.NameProtectionExamples in IncorrectlyResolvedReference vulnerable.protection.reference "fake/../protected/secret"
) :=
CWE.aliasProtectionBypass_implies_incorrectResolution CWE.NameProtectionExamples.parent_cancellation_lifts

theorem name_parent_protected_denied : (
open CWE CWE.NameProtectionExamples CWE.PathEquivalenceExamples in ¬ CWE.NameProtectionExamples.vulnerable.protection.permits "fake/../protected/secret" protectedName protectedObject
) :=
CWE.NameProtectionExamples.original_name_rejected

theorem name_parent_alternative_admitted : (
open CWE CWE.NameProtectionExamples CWE.PathEquivalenceExamples in CWE.NameProtectionExamples.vulnerable.protection.permits "fake/../protected/secret" "fake/../protected/secret" protectedObject
) :=
CWE.NameProtectionExamples.alternative_name_admitted

theorem name_parent_without_disclosure : (
open CWE CWE.NameProtectionExamples in ParentCancellationBypass vulnerable "fake/../protected/secret" ∧ ¬ PathEquivalenceDisclosure CWE.PathEquivalenceExamples.nonreading "fake/../protected/secret"
) :=
CWE.NameProtectionExamples.unauthorized_action_need_not_disclose

theorem name_parent_disclosure_lifts : (
open CWE CWE.NameProtectionExamples in PathEquivalenceDisclosure (vulnerable.protection.withDisclosure CWE.PathEquivalenceExamples.vulnerable.discloses CWE.PathEquivalenceExamples.vulnerable.disclosureBinding) "fake/../protected/secret"
) :=
CWE.NameProtectionExamples.disclosure_adds_parent_41

theorem name_parent_internal_safe : (
open CWE CWE.NameProtectionExamples in ∀ request, ¬ ParentCancellationBypass (cancellationInput CWE.PathEquivalenceExamples.spellingGate false) request
) :=
CWE.NameProtectionExamples.internal_input_is_not_57

theorem name_parent_public_safe : (
open CWE CWE.NameProtectionExamples in ¬ ParentCancellationBypass vulnerable "fake/../public/file"
) :=
CWE.NameProtectionExamples.public_cancellation_is_safe

theorem name_parent_literal_dot : (
open CWE CWE.NameProtectionExamples in ¬ vulnerable.approvedComponent "./../protected/secret" .slash ['.']
) :=
CWE.NameProtectionExamples.literal_dot_directory_is_not_cancellation

theorem name_parent_actual_effect : (
open CWE CWE.NameProtectionExamples CWE.PathEquivalenceExamples in protectedObject ≠ CWE.PathExamples.ignoringParents CWE.PathExamples.root cancellation.alternative
) :=
CWE.NameProtectionExamples.cancellation_has_actual_effect

theorem name_parent_guarded_aliases : (
open CWE CWE.NameProtectionExamples in ∀ request, ¬ AliasProtectionBypass guarded.protection request
) :=
CWE.NameProtectionExamples.guarded_aliases_safe

theorem name_parent_guarded_all : (
open CWE CWE.NameProtectionExamples in ∀ request, ¬ ParentCancellationBypass guarded request
) :=
CWE.NameProtectionExamples.guarded_parent_cancellation_safe

theorem name_short_bypass : (
open CWE CWE.ShortNameExamples in WindowsShortNameBypass vulnerable shortName
) :=
CWE.ShortNameExamples.assigned_short_name_bypasses

theorem name_short_alias_bypass : (
open CWE CWE.ShortNameExamples in AliasProtectionBypass vulnerable.protection shortName
) :=
CWE.ShortNameExamples.short_name_lifts

theorem name_short_incorrect_resolution : (
open CWE CWE.ShortNameExamples in IncorrectlyResolvedReference vulnerable.protection.reference shortName
) :=
CWE.aliasProtectionBypass_implies_incorrectResolution CWE.ShortNameExamples.short_name_lifts

theorem name_short_same_object : (
open CWE CWE.ShortNameExamples in resolve longName = resolve shortName ∧ resolve shortName = 0
) :=
CWE.ShortNameExamples.actual_assignment_fixes_identity

theorem name_short_long_denied : (
open CWE CWE.ShortNameExamples in ¬ vulnerable.protection.permits shortName longName 0
) :=
CWE.ShortNameExamples.long_name_denied

theorem name_short_admitted : (
open CWE CWE.ShortNameExamples in vulnerable.protection.permits shortName shortName 0
) :=
CWE.ShortNameExamples.short_name_admitted

theorem name_short_without_disclosure : (
open CWE CWE.ShortNameExamples in ¬ PathEquivalenceDisclosure (vulnerable.protection.withDisclosure (fun _ _ _ => False) (fun _ _ _ h => False.elim h)) shortName
) :=
CWE.ShortNameExamples.short_name_need_not_disclose

theorem name_short_disclosure_lifts : (
open CWE CWE.ShortNameExamples in PathEquivalenceDisclosure (vulnerable.protection.withDisclosure vulnerable.protection.reference.uses (fun _ _ _ h => h)) shortName
) :=
CWE.ShortNameExamples.reading_short_name_lifts_to_41

theorem name_short_unassigned_safe : (
open CWE CWE.ShortNameExamples in ∀ request, ¬ WindowsShortNameBypass (input spellingGate true false) request
) :=
CWE.ShortNameExamples.disabled_assignment_is_not_58

theorem name_short_nonwindows_safe : (
open CWE CWE.ShortNameExamples in ∀ request, ¬ WindowsShortNameBypass (input spellingGate false true) request
) :=
CWE.ShortNameExamples.nonwindows_is_not_58

theorem name_short_guess_not_assigned : (
open CWE CWE.ShortNameExamples in ¬ vulnerable.assigned shortName longName "SECRET~2.TXT" 0
) :=
CWE.ShortNameExamples.guessed_name_is_not_assigned

theorem name_short_guess_other_object : (
open CWE CWE.ShortNameExamples in resolve "SECRET~2.TXT" = 1
) :=
CWE.ShortNameExamples.guessed_name_can_name_a_different_object

theorem name_short_wrong_object : (
open CWE CWE.ShortNameExamples in ¬ vulnerable.assigned shortName longName shortName 1
) :=
CWE.ShortNameExamples.wrong_object_is_not_assignment

theorem name_short_guarded_aliases : (
open CWE CWE.ShortNameExamples in ∀ request, ¬ AliasProtectionBypass guarded.protection request
) :=
CWE.ShortNameExamples.guarded_aliases_safe

theorem name_short_guarded_all : (
open CWE CWE.ShortNameExamples in ∀ request, ¬ WindowsShortNameBypass guarded request
) :=
CWE.ShortNameExamples.guarded_short_name_safe

theorem name_short_guarded_output : (
open CWE CWE.ShortNameExamples in ∀ name returned, select name = some returned → intended returned
) :=
by intro name returned delivered; exact CWE.ShortNameExamples.select_returns_intended delivered

theorem name_short_guard_rejects : (
open CWE CWE.ShortNameExamples in select shortName = none
) :=
CWE.ShortNameExamples.select_rejects_short_name

theorem case_57_to_41 : (
open CWE in ∀ {R T : Type} {m : ParentCancellationInput R T} {q : R} {read : R → String → T → Prop} {uses : ∀ r n t, read r n t → m.protection.reference.uses r n t}, ParentCancellationBypass m q → (∀ n t, m.protection.reference.uses q n t → read q n t) → PathEquivalenceDisclosure (m.protection.withDisclosure read uses) q
) :=
open CWE in fun child read => disclosedUses_lift_aliasProtectionBypass (parentCancellationBypass_implies_aliasProtectionBypass child) read

theorem case_58_to_41 : (
open CWE in ∀ {R T : Type} {m : ShortNameInput R T} {q : R} {read : R → String → T → Prop} {uses : ∀ r n t, read r n t → m.protection.reference.uses r n t}, WindowsShortNameBypass m q → (∀ n t, m.protection.reference.uses q n t → read q n t) → PathEquivalenceDisclosure (m.protection.withDisclosure read uses) q
) :=
open CWE in fun child read => disclosedUses_lift_aliasProtectionBypass (windowsShortNameBypass_implies_aliasProtectionBypass child) read

end VulnologyTests.Proofs.NameProtection
