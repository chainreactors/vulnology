import Vulnology.CWE.EntityBehaviorProtocol

namespace CWE.EntityBehaviorExamples

open EntityBehaviorProtocol

def portable : Environment where
  current := .oldVersion
  deployments := [.oldVersion, .newVersion]
  specifications := fun platform _ => some ⟨
    match platform with | .oldVersion => .ascending | .newVersion => .descending, false⟩
  minimumGuaranteed := fun _ => some false

def pinned : Environment where
  current := .oldVersion
  deployments := [.oldVersion]
  specifications := fun _ _ => some ⟨.ascending, false⟩
  minimumGuaranteed := fun _ => some true

def obsoleteVersion : Environment :=
  { pinned with specifications := fun _ entity => some ⟨.ascending, entity == .api .legacy⟩ }

def missingVersion : Environment :=
  { portable with specifications := fun platform _ => some ⟨
    match platform with | .oldVersion => .ascending | .newVersion => .missing, false⟩ }

def request : Request := ⟨51, some 9, some 2⟩
def equalRequest : Request := ⟨52, some 2, some 2⟩

abbrev receipt (entity : Entity) (strategy : Strategy) : Receipt :=
  ⟨51, .oldVersion, entity, strategy, 9, 2, (2, 9), 2⟩

theorem actual_use : run (.use (.api .enumerate) .head) (some portable) request =
    .used (receipt (.api .enumerate) .head) := by dsimp (config := { failIfUnchanged := false }) [relianceModel, evolutionModel, functionUse] <;> decide

theorem actual_758 : RelianceOnUnguaranteedBehavior
    (relianceModel (.use (.api .enumerate) .head) portable request) () := by
  exact ⟨trivial, .api .enumerate, .head, portable, receipt (.api .enumerate) .head,
    .minimumFirst, ⟨rfl, by dsimp (config := { failIfUnchanged := false }) [relianceModel, evolutionModel, functionUse] <;> decide, rfl, rfl⟩, ⟨rfl, rfl⟩, by dsimp (config := { failIfUnchanged := false }) [relianceModel, evolutionModel, functionUse] <;> decide⟩

theorem data_structure_758 : RelianceOnUnguaranteedBehavior
    (relianceModel (.use .dataStructure .head) portable request) () := by
  exact ⟨trivial, .dataStructure, .head, portable, receipt .dataStructure .head,
    .minimumFirst, ⟨rfl, by dsimp (config := { failIfUnchanged := false }) [relianceModel, evolutionModel, functionUse] <;> decide, rfl, rfl⟩, ⟨rfl, rfl⟩, by dsimp (config := { failIfUnchanged := false }) [relianceModel, evolutionModel, functionUse] <;> decide⟩

theorem alternative_changes_actual_result :
    run (.use (.api .enumerate) .head) (some { portable with current := .newVersion }) request =
      .used ⟨51, .newVersion, .api .enumerate, .head, 9, 2, (9, 2), 9⟩ := by dsimp (config := { failIfUnchanged := false }) [relianceModel, evolutionModel, functionUse] <;> decide

theorem equal_inputs_still_rely : RelianceOnUnguaranteedBehavior
    (relianceModel (.use (.api .enumerate) .head) portable equalRequest) () := by
  exact ⟨trivial, .api .enumerate, .head, portable,
    ⟨52, .oldVersion, .api .enumerate, .head, 2, 2, (2, 2), 2⟩,
    .minimumFirst, ⟨rfl, by dsimp (config := { failIfUnchanged := false }) [relianceModel, evolutionModel, functionUse] <;> decide, rfl, rfl⟩, ⟨rfl, rfl⟩, by dsimp (config := { failIfUnchanged := false }) [relianceModel, evolutionModel, functionUse] <;> decide⟩

theorem actual_474 : UseOfFunctionWithInconsistentImplementations
    (evolutionModel (.use (.api .enumerate) .head) portable request) () := by
  exact ⟨trivial, .enumerate, .head, portable, receipt (.api .enumerate) .head,
    ⟨⟨by dsimp (config := { failIfUnchanged := false }) [relianceModel, evolutionModel, functionUse] <;> decide, rfl, rfl⟩, rfl, by dsimp (config := { failIfUnchanged := false }) [relianceModel, evolutionModel, functionUse] <;> decide⟩, by dsimp (config := { failIfUnchanged := false }) [relianceModel, evolutionModel, functionUse] <;> decide,
    .oldVersion, .newVersion, by dsimp (config := { failIfUnchanged := false }) [relianceModel, evolutionModel, functionUse] <;> decide, by dsimp (config := { failIfUnchanged := false }) [relianceModel, evolutionModel, functionUse] <;> decide, by dsimp (config := { failIfUnchanged := false }) [relianceModel, evolutionModel, functionUse] <;> decide⟩

/-- An order-independent consumer still uses a cross-platform inconsistent
function. The Base does not require reliance or a current incorrect result. -/
theorem sorted_474 : UseOfFunctionWithInconsistentImplementations
    (evolutionModel (.use (.api .enumerate) .sorted) portable request) () := by
  exact ⟨trivial, .enumerate, .sorted, portable, receipt (.api .enumerate) .sorted,
    ⟨⟨by dsimp (config := { failIfUnchanged := false }) [relianceModel, evolutionModel, functionUse] <;> decide, rfl, rfl⟩, rfl, by dsimp (config := { failIfUnchanged := false }) [relianceModel, evolutionModel, functionUse] <;> decide⟩, by dsimp (config := { failIfUnchanged := false }) [relianceModel, evolutionModel, functionUse] <;> decide,
    .oldVersion, .newVersion, by dsimp (config := { failIfUnchanged := false }) [relianceModel, evolutionModel, functionUse] <;> decide, by dsimp (config := { failIfUnchanged := false }) [relianceModel, evolutionModel, functionUse] <;> decide, by dsimp (config := { failIfUnchanged := false }) [relianceModel, evolutionModel, functionUse] <;> decide⟩

theorem sorted_not_758 : ¬ RelianceOnUnguaranteedBehavior
    (relianceModel (.use (.api .enumerate) .sorted) portable request) () :=
  sorted_no_reliance _ _ _

theorem known_absent_other_platform_474 : UseOfFunctionWithInconsistentImplementations
    (evolutionModel (.use (.api .enumerate) .head) missingVersion request) () := by
  exact ⟨trivial, .enumerate, .head, missingVersion, receipt (.api .enumerate) .head,
    ⟨⟨by dsimp (config := { failIfUnchanged := false }) [relianceModel, evolutionModel, functionUse] <;> decide, rfl, rfl⟩, rfl, by dsimp (config := { failIfUnchanged := false }) [relianceModel, evolutionModel, functionUse] <;> decide⟩, by dsimp (config := { failIfUnchanged := false }) [relianceModel, evolutionModel, functionUse] <;> decide,
    .oldVersion, .newVersion, by dsimp (config := { failIfUnchanged := false }) [relianceModel, evolutionModel, functionUse] <;> decide, by dsimp (config := { failIfUnchanged := false }) [relianceModel, evolutionModel, functionUse] <;> decide, by dsimp (config := { failIfUnchanged := false }) [relianceModel, evolutionModel, functionUse] <;> decide⟩

theorem pinned_758_excluded (program request) :
    ¬ RelianceOnUnguaranteedBehavior (relianceModel program pinned request) () :=
  pinnedGuarantee_no_reliance _ _ _ (fun _ => rfl)

theorem pinned_474_excluded (program request) :
    ¬ UseOfFunctionWithInconsistentImplementations (evolutionModel program pinned request) () :=
  singletonDeployment_no_inconsistency _ _ _ rfl

theorem portable_477_excluded (program request) :
    ¬ UseOfObsoleteFunction (evolutionModel program portable request) () := by
  apply currentSpecification_no_obsolete
  intro function specification known
  cases function <;> simp [portable] at known <;> cases known <;> rfl

theorem actual_477 : UseOfObsoleteFunction
    (evolutionModel (.use (.api .legacy) .head) obsoleteVersion request) () := by
  exact ⟨trivial, .legacy, .head, obsoleteVersion, receipt (.api .legacy) .head,
    ⟨⟨by dsimp (config := { failIfUnchanged := false }) [relianceModel, evolutionModel, functionUse] <;> decide, rfl, rfl⟩, rfl, by dsimp (config := { failIfUnchanged := false }) [relianceModel, evolutionModel, functionUse] <;> decide⟩, by dsimp (config := { failIfUnchanged := false }) [relianceModel, evolutionModel, functionUse] <;> decide,
    ⟨⟨.ascending, true⟩, rfl, rfl⟩⟩

theorem obsolete_not_758 (program request) :
    ¬ RelianceOnUnguaranteedBehavior (relianceModel program obsoleteVersion request) () :=
  pinnedGuarantee_no_reliance _ _ _ (fun _ => rfl)

theorem obsolete_not_474 (program request) :
    ¬ UseOfFunctionWithInconsistentImplementations (evolutionModel program obsoleteVersion request) () :=
  singletonDeployment_no_inconsistency _ _ _ rfl

theorem all_unknown_audited (entity strategy request history) :
    execute (run (.use entity strategy)) none request history =
      (.error .unknownEnvironment, history ++ [⟨request.occurrence, .error .unknownEnvironment⟩]) := rfl

theorem all_missing_first_audited (entity strategy occurrence history) :
    execute (run (.use entity strategy)) (some pinned) ⟨occurrence, none, some 2⟩ history =
      (.error .missingFirst, history ++ [⟨occurrence, .error .missingFirst⟩]) := by
  cases entity with
  | dataStructure => rfl
  | api function => cases function <;> rfl

theorem explicit_unknown_specification :
    run (.use (.api .enumerate) .head)
      (some { portable with specifications := fun platform entity =>
        if platform = .newVersion then none else portable.specifications platform entity }) request =
      .error .unknownSpecification := by dsimp (config := { failIfUnchanged := false }) [relianceModel, evolutionModel, functionUse] <;> decide

theorem explicit_unknown_guarantee :
    run (.use (.api .enumerate) .head)
      (some { pinned with minimumGuaranteed := fun _ => none }) request =
      .error .unknownGuarantee := by dsimp (config := { failIfUnchanged := false }) [relianceModel, evolutionModel, functionUse] <;> decide

theorem explicit_inconsistent_guarantee :
    run (.use (.api .enumerate) .head)
      (some { portable with minimumGuaranteed := fun _ => some true }) request =
      .error .inconsistentGuarantee := by dsimp (config := { failIfUnchanged := false }) [relianceModel, evolutionModel, functionUse] <;> decide

theorem known_missing_is_unavailable :
    run (.use (.api .enumerate) .head) (some { missingVersion with current := .newVersion }) request =
      .error .unavailableFunction := by dsimp (config := { failIfUnchanged := false }) [relianceModel, evolutionModel, functionUse] <;> decide

theorem explicit_missing_second :
    run (.use (.api .enumerate) .head) (some pinned) { request with second := none } =
      .error .missingSecond := by dsimp (config := { failIfUnchanged := false }) [relianceModel, evolutionModel, functionUse] <;> decide

theorem explicit_outside_deployment :
    run (.use (.api .enumerate) .head) (some { pinned with current := .newVersion }) request =
      .error .currentOutsideDeployment := by dsimp (config := { failIfUnchanged := false }) [relianceModel, evolutionModel, functionUse] <;> decide

theorem all_pinned_head_available (entity occurrence first second) :
    run (.use entity .head) (some pinned) ⟨occurrence, some first, some second⟩ =
      .used ⟨occurrence, .oldVersion, entity, .head, first, second,
        (min first second, max first second), min first second⟩ := by
  cases entity with
  | dataStructure => rfl
  | api function => cases function <;> rfl

theorem all_constant_no_758 (value environment request) :
    ¬ RelianceOnUnguaranteedBehavior (relianceModel (.constant value) environment request) () :=
  noActualUse_no_reliance _ _ _ (fun _ impossible => by cases impossible)

theorem all_constant_no_functions (value environment request) :
    ¬ UseOfFunctionWithInconsistentImplementations (evolutionModel (.constant value) environment request) () ∧
    ¬ UseOfObsoleteFunction (evolutionModel (.constant value) environment request) () :=
  noActualUse_no_function_evolution _ _ _ (fun _ impossible => by cases impossible)

theorem all_rejected_no_758 (environment request) :
    ¬ RelianceOnUnguaranteedBehavior (relianceModel .deny environment request) () :=
  noActualUse_no_reliance _ _ _ (fun _ impossible => by cases impossible)

theorem all_rejected_no_functions (environment request) :
    ¬ UseOfFunctionWithInconsistentImplementations (evolutionModel .deny environment request) () ∧
    ¬ UseOfObsoleteFunction (evolutionModel .deny environment request) () :=
  noActualUse_no_function_evolution _ _ _ (fun _ impossible => by cases impossible)

theorem same_platform_contracts_exclude_474 (program request) :
    ¬ UseOfFunctionWithInconsistentImplementations
      (evolutionModel program { pinned with deployments := [.oldVersion, .newVersion] } request) () := by
  apply consistentDeployment_excludes_474
  intro _ _ _ _ _
  rfl

theorem current_legacy_name_no_477 :
    run (.use (.api .legacy) .head) (some portable) request =
      .used (receipt (.api .legacy) .head) ∧
    ¬ UseOfObsoleteFunction (evolutionModel (.use (.api .legacy) .head) portable request) () :=
  ⟨by decide, portable_477_excluded _ _⟩

theorem sorted_alternative_really_available :
    run (.use (.api .enumerate) .sorted) (some { portable with current := .newVersion }) request =
      .used ⟨51, .newVersion, .api .enumerate, .sorted, 9, 2, (9, 2), 2⟩ := by decide

end CWE.EntityBehaviorExamples
