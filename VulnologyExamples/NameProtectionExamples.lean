import Vulnology.Mod.PathEquivalence
import Vulnology.CWE.DirectoryParentPaths
import Vulnology.CWE.CWE58WindowsShortName

namespace CWE.NameProtectionExamples

open ParentPathSyntax PathExamples PathEquivalenceExamples

def protection (gate : String → Bool) : PathNameProtection String Location where
  toPathAliases := (PathEquivalenceExamples.model gate false).toPathAliases
  permits := fun _ name _ => gate name = true
  useBinding := fun _ _ _ h => h.2.1

def cancellationInput (gate : String → Bool) (external : Bool) : ParentCancellationInput String Location where
  protection := protection gate
  externallyConstructed := fun input name => external = true ∧ name = input
  approvedComponent := fun _ => NormalName
  componentBinding := fun _ _ _ h => h
  cancels := fun input form target =>
    form.alternative = input ∧ form.separator = .slash ∧ form.AtBoundary ∧
      NormalName form.separator form.fake ∧ NormalName form.separator form.real ∧
      NormalName form.separator form.filename ∧ aliases form.protectedName form.alternative target ∧
      target ≠ ignoringParents root form.alternative
  cancellationBinding := fun _ _ _ h =>
    ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩

def cancellation : Cancellation := ⟨[], "fake".toList, "protected".toList, "secret".toList, .slash⟩

abbrev vulnerable := cancellationInput spellingGate true
abbrev guarded := cancellationInput (fun name => decide (intended (PathEquivalenceExamples.resolve name))) true

theorem parent_cancellation_bypasses : ParentCancellationBypass vulnerable "fake/../protected/secret" := by
  refine ⟨trivial, cancellation, protectedObject, ⟨rfl, rfl⟩, ?_, ?_⟩
  · exact ⟨rfl, rfl, Or.inl rfl,
      by dsimp [NormalName, cancellation]; decide,
      by dsimp [NormalName, cancellation]; decide,
      by dsimp [NormalName, cancellation]; decide,
      ⟨by decide, rfl, rfl, Or.inr (Or.inr (by decide))⟩, by decide⟩
  · exact ⟨⟨by decide, rfl, rfl, Or.inr (Or.inr (by decide))⟩,
      (fun h => Bool.noConfusion h), rfl, ⟨rfl, rfl, rfl⟩, fun h => h rfl⟩

theorem parent_cancellation_lifts : AliasProtectionBypass vulnerable.protection "fake/../protected/secret" :=
  parentCancellationBypass_implies_aliasProtectionBypass parent_cancellation_bypasses

theorem original_name_rejected : ¬ vulnerable.protection.permits "fake/../protected/secret" protectedName protectedObject := by
  intro h
  cases h

theorem alternative_name_admitted : vulnerable.protection.permits
    "fake/../protected/secret" "fake/../protected/secret" protectedObject :=
  vulnerable.protection.useBinding _ _ _ ⟨rfl, rfl, rfl⟩

theorem unauthorized_action_need_not_disclose :
    ParentCancellationBypass vulnerable "fake/../protected/secret" ∧
      ¬ PathEquivalenceDisclosure nonreading "fake/../protected/secret" := by
  refine ⟨parent_cancellation_bypasses, ?_⟩
  apply noDisclosure_excludes_pathEquivalence
  intro _ _ h
  cases h.1

theorem disclosure_adds_parent_41 : PathEquivalenceDisclosure
    (vulnerable.protection.withDisclosure
      PathEquivalenceExamples.vulnerable.discloses PathEquivalenceExamples.vulnerable.disclosureBinding)
    "fake/../protected/secret" :=
  disclosedUses_lift_aliasProtectionBypass parent_cancellation_lifts (fun _ _ used => ⟨rfl, used⟩)

theorem internal_input_is_not_57 (input) :
    ¬ ParentCancellationBypass (cancellationInput spellingGate false) input := by
  rintro ⟨_, _, _, external, _⟩
  cases external.1

theorem public_cancellation_is_safe : ¬ ParentCancellationBypass vulnerable "fake/../public/file" := by
  rintro ⟨_, form, target, _, _, bypass⟩
  have supplied : form.alternative = "fake/../public/file" := bypass.2.2.1
  have resolved : target = PathEquivalenceExamples.resolve form.alternative := bypass.1.2.2.1
  rw [supplied] at resolved
  apply bypass.2.2.2.2
  change target ≠ protectedObject
  rw [resolved]
  decide

theorem literal_dot_directory_is_not_cancellation :
    ¬ (vulnerable.approvedComponent "./../protected/secret" .slash ['.']) := by
  intro h
  exact h.2.1 rfl

theorem cancellation_has_actual_effect :
    protectedObject ≠ ignoringParents root cancellation.alternative := by decide

theorem intended_all_uses {gate : String → Bool}
    (checked : ∀ name, gate name = true → intended (PathEquivalenceExamples.resolve name))
    (request name target) (used : (protection gate).reference.uses request name target) :
    (protection gate).reference.intended request target :=
  used.2.2.symm ▸ checked name used.2.1

theorem guarded_aliases_safe (request) : ¬ AliasProtectionBypass guarded.protection request :=
  intendedUses_exclude_aliasProtectionBypass
    (intended_all_uses (fun _ h => of_decide_eq_true h)) request

theorem guarded_parent_cancellation_safe (request) : ¬ ParentCancellationBypass guarded request :=
  safeAliasProtection_excludes_parentCancellationBypass (guarded_aliases_safe request)

end CWE.NameProtectionExamples

/-! This explicit namespace snapshot includes an actual assigned short-name
pair. No filename-to-short-name generation algorithm is assumed. -/
namespace CWE.ShortNameExamples

def longName : String := "Secret records.txt"
def shortName : String := "SECRET~1.TXT"

def resolve (name : String) : Nat := if name = longName ∨ name = shortName then 0 else 1
def intended (target : Nat) : Prop := target ≠ 0
instance (target : Nat) : Decidable (intended target) := inferInstanceAs (Decidable (_ ≠ _))

def spellingGate (name : String) : Bool := name != longName

def protection (gate : String → Bool) : PathNameProtection String Nat where
  reference := {
    inScope := fun _ => True
    supplied := fun input name => name = input
    resolves := fun _ name target => target = resolve name
    intended := fun _ => intended
    uses := fun input name target => name = input ∧ gate name = true ∧ target = resolve name }
  aliases := fun _ original alternative target =>
    original = longName ∧ alternative = shortName ∧ target = 0
  aliasBinding := by
    rintro _ original alternative target ⟨rfl, rfl, rfl⟩
    exact ⟨by decide, rfl, rfl⟩
  permits := fun _ name _ => gate name = true
  useBinding := fun _ _ _ h => h.2.1

def input (gate : String → Bool) (onWindows assigned83 : Bool) : ShortNameInput String Nat where
  protection := protection gate
  windows := fun _ => onWindows = true
  isLong := fun _ name => name = longName
  is83 := fun _ name => name = shortName
  assigned := fun _ original alternative target => onWindows = true ∧ assigned83 = true ∧
    original = longName ∧ alternative = shortName ∧ target = 0
  assignmentBinding := fun _ _ _ _ h => ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2⟩

abbrev vulnerable := input spellingGate true true
abbrev guarded := input (fun name => decide (intended (resolve name))) true true

theorem assigned_short_name_bypasses : WindowsShortNameBypass vulnerable shortName := by
  exact ⟨trivial, longName, shortName, 0, ⟨rfl, rfl, rfl, rfl, rfl⟩,
    ⟨⟨rfl, rfl, rfl⟩, (fun h => Bool.noConfusion h), rfl, ⟨rfl, rfl, rfl⟩, fun h => h rfl⟩⟩

theorem short_name_lifts : AliasProtectionBypass vulnerable.protection shortName :=
  windowsShortNameBypass_implies_aliasProtectionBypass assigned_short_name_bypasses

theorem actual_assignment_fixes_identity :
    resolve longName = resolve shortName ∧ resolve shortName = 0 := ⟨rfl, rfl⟩

theorem long_name_denied : ¬ vulnerable.protection.permits shortName longName 0 := by
  intro h
  cases h

theorem short_name_admitted : vulnerable.protection.permits shortName shortName 0 :=
  vulnerable.protection.useBinding _ _ _ ⟨rfl, rfl, rfl⟩

theorem short_name_need_not_disclose : ¬ PathEquivalenceDisclosure
    (vulnerable.protection.withDisclosure (fun _ _ _ => False) (fun _ _ _ h => False.elim h)) shortName := by
  apply noDisclosure_excludes_pathEquivalence
  intro _ _ h
  exact h

theorem reading_short_name_lifts_to_41 : PathEquivalenceDisclosure
    (vulnerable.protection.withDisclosure vulnerable.protection.reference.uses (fun _ _ _ h => h)) shortName :=
  disclosedUses_lift_aliasProtectionBypass short_name_lifts (fun _ _ h => h)

theorem disabled_assignment_is_not_58 (request) :
    ¬ WindowsShortNameBypass (input spellingGate true false) request := by
  apply noShortNameAssignments_exclude_windowsShortNameBypass
  intro _ _ _ h
  cases h.2.1

theorem nonwindows_is_not_58 (request) :
    ¬ WindowsShortNameBypass (input spellingGate false true) request := by
  apply noShortNameAssignments_exclude_windowsShortNameBypass
  intro _ _ _ h
  cases h.1

theorem guessed_name_is_not_assigned : ¬ vulnerable.assigned shortName longName "SECRET~2.TXT" 0 := by
  intro h
  exact (by decide : ("SECRET~2.TXT" : String) ≠ shortName) h.2.2.2.1

theorem guessed_name_can_name_a_different_object : resolve "SECRET~2.TXT" = 1 := rfl

theorem wrong_object_is_not_assignment : ¬ vulnerable.assigned shortName longName shortName 1 := by
  intro h
  cases h.2.2.2.2

theorem guarded_aliases_safe (request) : ¬ AliasProtectionBypass guarded.protection request := by
  apply intendedUses_exclude_aliasProtectionBypass
  intro _ name _ used
  have checked : intended (resolve name) := of_decide_eq_true used.2.1
  exact used.2.2.symm ▸ checked

theorem guarded_short_name_safe (request) : ¬ WindowsShortNameBypass guarded request :=
  safeAliasProtection_excludes_windowsShortNameBypass (guarded_aliases_safe request)

def select (name : String) : Option Nat := DataTransform.transformThenValidate resolve intended name

theorem select_returns_intended {name returned} (delivered : select name = some returned) : intended returned :=
  DataTransform.transformThenValidate_returns_valid delivered

theorem select_rejects_short_name : select shortName = none := rfl

end CWE.ShortNameExamples
