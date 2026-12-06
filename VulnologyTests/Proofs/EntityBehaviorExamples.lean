import VulnologyExamples.EntityBehaviorExamples

namespace VulnologyTests.Proofs.EntityBehaviorExamples

theorem entity_behavior_sorted_no_reliance : (
∀ (entity : CWE.EntityBehaviorProtocol.Entity)
  (environment : CWE.EntityBehaviorProtocol.Environment) (request : CWE.EntityBehaviorProtocol.Request),
  ¬CWE.RelianceOnUnguaranteedBehavior
      (CWE.EntityBehaviorProtocol.relianceModel
        (CWE.EntityBehaviorProtocol.Program.use entity CWE.EntityBehaviorProtocol.Strategy.sorted) environment request)
      ()
) :=
CWE.EntityBehaviorProtocol.sorted_no_reliance

theorem entity_behavior_noActualUse_no_reliance : (
∀ (program : CWE.EntityBehaviorProtocol.Program)
  (environment : CWE.EntityBehaviorProtocol.Environment) (request : CWE.EntityBehaviorProtocol.Request),
  (∀ (receipt : CWE.EntityBehaviorProtocol.Receipt),
      CWE.EntityBehaviorProtocol.run program (Option.some environment) request ≠
        CWE.EntityBehaviorProtocol.Result.used receipt) →
    ¬CWE.RelianceOnUnguaranteedBehavior (CWE.EntityBehaviorProtocol.relianceModel program environment request) ()
) :=
CWE.EntityBehaviorProtocol.noActualUse_no_reliance

theorem entity_behavior_noActualUse_no_function_evolution : (
∀ (program : CWE.EntityBehaviorProtocol.Program)
  (environment : CWE.EntityBehaviorProtocol.Environment) (request : CWE.EntityBehaviorProtocol.Request),
  (∀ (receipt : CWE.EntityBehaviorProtocol.Receipt),
      CWE.EntityBehaviorProtocol.run program (Option.some environment) request ≠
        CWE.EntityBehaviorProtocol.Result.used receipt) →
    ¬CWE.UseOfFunctionWithInconsistentImplementations
          (CWE.EntityBehaviorProtocol.evolutionModel program environment request) () ∧
      ¬CWE.UseOfObsoleteFunction (CWE.EntityBehaviorProtocol.evolutionModel program environment request) ()
) :=
CWE.EntityBehaviorProtocol.noActualUse_no_function_evolution

theorem entity_behavior_pinnedGuarantee_no_reliance : (
∀ (program : CWE.EntityBehaviorProtocol.Program)
  (environment : CWE.EntityBehaviorProtocol.Environment) (request : CWE.EntityBehaviorProtocol.Request),
  (∀ (entity : CWE.EntityBehaviorProtocol.Entity), environment.minimumGuaranteed entity = Option.some Bool.true) →
    ¬CWE.RelianceOnUnguaranteedBehavior (CWE.EntityBehaviorProtocol.relianceModel program environment request) ()
) :=
CWE.EntityBehaviorProtocol.pinnedGuarantee_no_reliance

theorem entity_behavior_singletonDeployment_no_inconsistency : (
∀ (program : CWE.EntityBehaviorProtocol.Program)
  (environment : CWE.EntityBehaviorProtocol.Environment) (request : CWE.EntityBehaviorProtocol.Request),
  environment.deployments = [environment.current] →
    ¬CWE.UseOfFunctionWithInconsistentImplementations
        (CWE.EntityBehaviorProtocol.evolutionModel program environment request) ()
) :=
CWE.EntityBehaviorProtocol.singletonDeployment_no_inconsistency

theorem entity_behavior_currentSpecification_no_obsolete : (
∀ (program : CWE.EntityBehaviorProtocol.Program)
  (environment : CWE.EntityBehaviorProtocol.Environment) (request : CWE.EntityBehaviorProtocol.Request),
  (∀ (function : CWE.EntityBehaviorProtocol.Function) (specification : CWE.EntityBehaviorProtocol.Specification),
      environment.specifications environment.current (CWE.EntityBehaviorProtocol.Entity.api function) =
          Option.some specification →
        specification.obsolete = Bool.false) →
    ¬CWE.UseOfObsoleteFunction (CWE.EntityBehaviorProtocol.evolutionModel program environment request) ()
) :=
CWE.EntityBehaviorProtocol.currentSpecification_no_obsolete

theorem entity_behavior_execute_audit : (
∀ (operation : CWE.EntityBehaviorProtocol.Operation)
  (environment : Option CWE.EntityBehaviorProtocol.Environment) (request : CWE.EntityBehaviorProtocol.Request)
  (history : List CWE.EntityBehaviorProtocol.Audit),
  (CWE.EntityBehaviorProtocol.execute operation environment request history).snd =
    history ++
      [{ occurrence := request.occurrence,
          outcome :=
            CWE.EntityBehaviorProtocol.outcome
              (CWE.EntityBehaviorProtocol.execute operation environment request history).fst }]
) :=
CWE.EntityBehaviorProtocol.execute_audit

theorem entity_behavior_actual_use : (
CWE.EntityBehaviorProtocol.run
    (CWE.EntityBehaviorProtocol.Program.use
      (CWE.EntityBehaviorProtocol.Entity.api CWE.EntityBehaviorProtocol.Function.enumerate)
      CWE.EntityBehaviorProtocol.Strategy.head)
    (Option.some CWE.EntityBehaviorExamples.portable) CWE.EntityBehaviorExamples.request =
  CWE.EntityBehaviorProtocol.Result.used
    (CWE.EntityBehaviorExamples.receipt
      (CWE.EntityBehaviorProtocol.Entity.api CWE.EntityBehaviorProtocol.Function.enumerate)
      CWE.EntityBehaviorProtocol.Strategy.head)
) :=
CWE.EntityBehaviorExamples.actual_use

theorem entity_behavior_actual_758 : (
CWE.RelianceOnUnguaranteedBehavior
  (CWE.EntityBehaviorProtocol.relianceModel
    (CWE.EntityBehaviorProtocol.Program.use
      (CWE.EntityBehaviorProtocol.Entity.api CWE.EntityBehaviorProtocol.Function.enumerate)
      CWE.EntityBehaviorProtocol.Strategy.head)
    CWE.EntityBehaviorExamples.portable CWE.EntityBehaviorExamples.request)
  ()
) :=
CWE.EntityBehaviorExamples.actual_758

theorem entity_behavior_data_structure_758 : (
CWE.RelianceOnUnguaranteedBehavior
  (CWE.EntityBehaviorProtocol.relianceModel
    (CWE.EntityBehaviorProtocol.Program.use CWE.EntityBehaviorProtocol.Entity.dataStructure
      CWE.EntityBehaviorProtocol.Strategy.head)
    CWE.EntityBehaviorExamples.portable CWE.EntityBehaviorExamples.request)
  ()
) :=
CWE.EntityBehaviorExamples.data_structure_758

theorem entity_behavior_alternative_changes_actual_result : (
CWE.EntityBehaviorProtocol.run
    (CWE.EntityBehaviorProtocol.Program.use
      (CWE.EntityBehaviorProtocol.Entity.api CWE.EntityBehaviorProtocol.Function.enumerate)
      CWE.EntityBehaviorProtocol.Strategy.head)
    (Option.some
      (let __src := CWE.EntityBehaviorExamples.portable;
      { current := CWE.EntityBehaviorProtocol.Platform.newVersion, deployments := __src.deployments,
        specifications := __src.specifications, minimumGuaranteed := __src.minimumGuaranteed }))
    CWE.EntityBehaviorExamples.request =
  CWE.EntityBehaviorProtocol.Result.used
    { occurrence := 51, platform := CWE.EntityBehaviorProtocol.Platform.newVersion,
      entity := CWE.EntityBehaviorProtocol.Entity.api CWE.EntityBehaviorProtocol.Function.enumerate,
      strategy := CWE.EntityBehaviorProtocol.Strategy.head, first := 9, second := 2, enumerated := (9, 2), value := 9 }
) :=
CWE.EntityBehaviorExamples.alternative_changes_actual_result

theorem entity_behavior_equal_inputs_still_rely : (
CWE.RelianceOnUnguaranteedBehavior
  (CWE.EntityBehaviorProtocol.relianceModel
    (CWE.EntityBehaviorProtocol.Program.use
      (CWE.EntityBehaviorProtocol.Entity.api CWE.EntityBehaviorProtocol.Function.enumerate)
      CWE.EntityBehaviorProtocol.Strategy.head)
    CWE.EntityBehaviorExamples.portable CWE.EntityBehaviorExamples.equalRequest)
  ()
) :=
CWE.EntityBehaviorExamples.equal_inputs_still_rely

theorem entity_behavior_actual_474 : (
CWE.UseOfFunctionWithInconsistentImplementations
  (CWE.EntityBehaviorProtocol.evolutionModel
    (CWE.EntityBehaviorProtocol.Program.use
      (CWE.EntityBehaviorProtocol.Entity.api CWE.EntityBehaviorProtocol.Function.enumerate)
      CWE.EntityBehaviorProtocol.Strategy.head)
    CWE.EntityBehaviorExamples.portable CWE.EntityBehaviorExamples.request)
  ()
) :=
CWE.EntityBehaviorExamples.actual_474

theorem entity_behavior_sorted_474 : (
CWE.UseOfFunctionWithInconsistentImplementations
  (CWE.EntityBehaviorProtocol.evolutionModel
    (CWE.EntityBehaviorProtocol.Program.use
      (CWE.EntityBehaviorProtocol.Entity.api CWE.EntityBehaviorProtocol.Function.enumerate)
      CWE.EntityBehaviorProtocol.Strategy.sorted)
    CWE.EntityBehaviorExamples.portable CWE.EntityBehaviorExamples.request)
  ()
) :=
CWE.EntityBehaviorExamples.sorted_474

theorem entity_behavior_sorted_not_758 : (
¬CWE.RelianceOnUnguaranteedBehavior
    (CWE.EntityBehaviorProtocol.relianceModel
      (CWE.EntityBehaviorProtocol.Program.use
        (CWE.EntityBehaviorProtocol.Entity.api CWE.EntityBehaviorProtocol.Function.enumerate)
        CWE.EntityBehaviorProtocol.Strategy.sorted)
      CWE.EntityBehaviorExamples.portable CWE.EntityBehaviorExamples.request)
    ()
) :=
CWE.EntityBehaviorExamples.sorted_not_758

theorem entity_behavior_known_absent_other_platform_474 : (
CWE.UseOfFunctionWithInconsistentImplementations
  (CWE.EntityBehaviorProtocol.evolutionModel
    (CWE.EntityBehaviorProtocol.Program.use
      (CWE.EntityBehaviorProtocol.Entity.api CWE.EntityBehaviorProtocol.Function.enumerate)
      CWE.EntityBehaviorProtocol.Strategy.head)
    CWE.EntityBehaviorExamples.missingVersion CWE.EntityBehaviorExamples.request)
  ()
) :=
CWE.EntityBehaviorExamples.known_absent_other_platform_474

theorem entity_behavior_pinned_758_excluded : (
∀ (program : CWE.EntityBehaviorProtocol.Program)
  (request : CWE.EntityBehaviorProtocol.Request),
  ¬CWE.RelianceOnUnguaranteedBehavior
      (CWE.EntityBehaviorProtocol.relianceModel program CWE.EntityBehaviorExamples.pinned request) ()
) :=
CWE.EntityBehaviorExamples.pinned_758_excluded

theorem entity_behavior_pinned_474_excluded : (
∀ (program : CWE.EntityBehaviorProtocol.Program)
  (request : CWE.EntityBehaviorProtocol.Request),
  ¬CWE.UseOfFunctionWithInconsistentImplementations
      (CWE.EntityBehaviorProtocol.evolutionModel program CWE.EntityBehaviorExamples.pinned request) ()
) :=
CWE.EntityBehaviorExamples.pinned_474_excluded

theorem entity_behavior_portable_477_excluded : (
∀ (program : CWE.EntityBehaviorProtocol.Program)
  (request : CWE.EntityBehaviorProtocol.Request),
  ¬CWE.UseOfObsoleteFunction
      (CWE.EntityBehaviorProtocol.evolutionModel program CWE.EntityBehaviorExamples.portable request) ()
) :=
CWE.EntityBehaviorExamples.portable_477_excluded

theorem entity_behavior_actual_477 : (
CWE.UseOfObsoleteFunction
  (CWE.EntityBehaviorProtocol.evolutionModel
    (CWE.EntityBehaviorProtocol.Program.use
      (CWE.EntityBehaviorProtocol.Entity.api CWE.EntityBehaviorProtocol.Function.legacy)
      CWE.EntityBehaviorProtocol.Strategy.head)
    CWE.EntityBehaviorExamples.obsoleteVersion CWE.EntityBehaviorExamples.request)
  ()
) :=
CWE.EntityBehaviorExamples.actual_477

theorem entity_behavior_obsolete_not_758 : (
∀ (program : CWE.EntityBehaviorProtocol.Program)
  (request : CWE.EntityBehaviorProtocol.Request),
  ¬CWE.RelianceOnUnguaranteedBehavior
      (CWE.EntityBehaviorProtocol.relianceModel program CWE.EntityBehaviorExamples.obsoleteVersion request) ()
) :=
CWE.EntityBehaviorExamples.obsolete_not_758

theorem entity_behavior_obsolete_not_474 : (
∀ (program : CWE.EntityBehaviorProtocol.Program)
  (request : CWE.EntityBehaviorProtocol.Request),
  ¬CWE.UseOfFunctionWithInconsistentImplementations
      (CWE.EntityBehaviorProtocol.evolutionModel program CWE.EntityBehaviorExamples.obsoleteVersion request) ()
) :=
CWE.EntityBehaviorExamples.obsolete_not_474

theorem entity_behavior_all_unknown_audited : (
∀ (entity : CWE.EntityBehaviorProtocol.Entity)
  (strategy : CWE.EntityBehaviorProtocol.Strategy) (request : CWE.EntityBehaviorProtocol.Request)
  (history : List CWE.EntityBehaviorProtocol.Audit),
  CWE.EntityBehaviorProtocol.execute
      (CWE.EntityBehaviorProtocol.run (CWE.EntityBehaviorProtocol.Program.use entity strategy)) Option.none request
      history =
    (CWE.EntityBehaviorProtocol.Result.error CWE.EntityBehaviorProtocol.Failure.unknownEnvironment,
      history ++
        [{ occurrence := request.occurrence,
            outcome :=
              CWE.EntityBehaviorProtocol.AuditOutcome.error CWE.EntityBehaviorProtocol.Failure.unknownEnvironment }])
) :=
CWE.EntityBehaviorExamples.all_unknown_audited

theorem entity_behavior_all_missing_first_audited : (
∀ (entity : CWE.EntityBehaviorProtocol.Entity)
  (strategy : CWE.EntityBehaviorProtocol.Strategy) (occurrence : Nat) (history : List CWE.EntityBehaviorProtocol.Audit),
  CWE.EntityBehaviorProtocol.execute
      (CWE.EntityBehaviorProtocol.run (CWE.EntityBehaviorProtocol.Program.use entity strategy))
      (Option.some CWE.EntityBehaviorExamples.pinned)
      { occurrence := occurrence, first := Option.none, second := Option.some 2 } history =
    (CWE.EntityBehaviorProtocol.Result.error CWE.EntityBehaviorProtocol.Failure.missingFirst,
      history ++
        [{ occurrence := occurrence,
            outcome := CWE.EntityBehaviorProtocol.AuditOutcome.error CWE.EntityBehaviorProtocol.Failure.missingFirst }])
) :=
CWE.EntityBehaviorExamples.all_missing_first_audited

theorem entity_behavior_explicit_unknown_specification : (
CWE.EntityBehaviorProtocol.run
    (CWE.EntityBehaviorProtocol.Program.use
      (CWE.EntityBehaviorProtocol.Entity.api CWE.EntityBehaviorProtocol.Function.enumerate)
      CWE.EntityBehaviorProtocol.Strategy.head)
    (Option.some
      (let __src := CWE.EntityBehaviorExamples.portable;
      { current := __src.current, deployments := __src.deployments,
        specifications := fun platform entity =>
          if platform = CWE.EntityBehaviorProtocol.Platform.newVersion then Option.none
          else CWE.EntityBehaviorExamples.portable.specifications platform entity,
        minimumGuaranteed := __src.minimumGuaranteed }))
    CWE.EntityBehaviorExamples.request =
  CWE.EntityBehaviorProtocol.Result.error CWE.EntityBehaviorProtocol.Failure.unknownSpecification
) :=
CWE.EntityBehaviorExamples.explicit_unknown_specification

theorem entity_behavior_explicit_unknown_guarantee : (
CWE.EntityBehaviorProtocol.run
    (CWE.EntityBehaviorProtocol.Program.use
      (CWE.EntityBehaviorProtocol.Entity.api CWE.EntityBehaviorProtocol.Function.enumerate)
      CWE.EntityBehaviorProtocol.Strategy.head)
    (Option.some
      (let __src := CWE.EntityBehaviorExamples.pinned;
      { current := __src.current, deployments := __src.deployments, specifications := __src.specifications,
        minimumGuaranteed := fun x => Option.none }))
    CWE.EntityBehaviorExamples.request =
  CWE.EntityBehaviorProtocol.Result.error CWE.EntityBehaviorProtocol.Failure.unknownGuarantee
) :=
CWE.EntityBehaviorExamples.explicit_unknown_guarantee

theorem entity_behavior_explicit_inconsistent_guarantee : (
CWE.EntityBehaviorProtocol.run
    (CWE.EntityBehaviorProtocol.Program.use
      (CWE.EntityBehaviorProtocol.Entity.api CWE.EntityBehaviorProtocol.Function.enumerate)
      CWE.EntityBehaviorProtocol.Strategy.head)
    (Option.some
      (let __src := CWE.EntityBehaviorExamples.portable;
      { current := __src.current, deployments := __src.deployments, specifications := __src.specifications,
        minimumGuaranteed := fun x => Option.some Bool.true }))
    CWE.EntityBehaviorExamples.request =
  CWE.EntityBehaviorProtocol.Result.error CWE.EntityBehaviorProtocol.Failure.inconsistentGuarantee
) :=
CWE.EntityBehaviorExamples.explicit_inconsistent_guarantee

theorem entity_behavior_known_missing_is_unavailable : (
CWE.EntityBehaviorProtocol.run
    (CWE.EntityBehaviorProtocol.Program.use
      (CWE.EntityBehaviorProtocol.Entity.api CWE.EntityBehaviorProtocol.Function.enumerate)
      CWE.EntityBehaviorProtocol.Strategy.head)
    (Option.some
      (let __src := CWE.EntityBehaviorExamples.missingVersion;
      { current := CWE.EntityBehaviorProtocol.Platform.newVersion, deployments := __src.deployments,
        specifications := __src.specifications, minimumGuaranteed := __src.minimumGuaranteed }))
    CWE.EntityBehaviorExamples.request =
  CWE.EntityBehaviorProtocol.Result.error CWE.EntityBehaviorProtocol.Failure.unavailableFunction
) :=
CWE.EntityBehaviorExamples.known_missing_is_unavailable

theorem entity_behavior_explicit_missing_second : (
CWE.EntityBehaviorProtocol.run
    (CWE.EntityBehaviorProtocol.Program.use
      (CWE.EntityBehaviorProtocol.Entity.api CWE.EntityBehaviorProtocol.Function.enumerate)
      CWE.EntityBehaviorProtocol.Strategy.head)
    (Option.some CWE.EntityBehaviorExamples.pinned)
    (let __src := CWE.EntityBehaviorExamples.request;
    { occurrence := __src.occurrence, first := __src.first, second := Option.none }) =
  CWE.EntityBehaviorProtocol.Result.error CWE.EntityBehaviorProtocol.Failure.missingSecond
) :=
CWE.EntityBehaviorExamples.explicit_missing_second

theorem entity_behavior_explicit_outside_deployment : (
CWE.EntityBehaviorProtocol.run
    (CWE.EntityBehaviorProtocol.Program.use
      (CWE.EntityBehaviorProtocol.Entity.api CWE.EntityBehaviorProtocol.Function.enumerate)
      CWE.EntityBehaviorProtocol.Strategy.head)
    (Option.some
      (let __src := CWE.EntityBehaviorExamples.pinned;
      { current := CWE.EntityBehaviorProtocol.Platform.newVersion, deployments := __src.deployments,
        specifications := __src.specifications, minimumGuaranteed := __src.minimumGuaranteed }))
    CWE.EntityBehaviorExamples.request =
  CWE.EntityBehaviorProtocol.Result.error CWE.EntityBehaviorProtocol.Failure.currentOutsideDeployment
) :=
CWE.EntityBehaviorExamples.explicit_outside_deployment

theorem entity_behavior_all_pinned_head_available : (
∀ (entity : CWE.EntityBehaviorProtocol.Entity)
  (occurrence first second : Nat),
  CWE.EntityBehaviorProtocol.run
      (CWE.EntityBehaviorProtocol.Program.use entity CWE.EntityBehaviorProtocol.Strategy.head)
      (Option.some CWE.EntityBehaviorExamples.pinned)
      { occurrence := occurrence, first := Option.some first, second := Option.some second } =
    CWE.EntityBehaviorProtocol.Result.used
      { occurrence := occurrence, platform := CWE.EntityBehaviorProtocol.Platform.oldVersion, entity := entity,
        strategy := CWE.EntityBehaviorProtocol.Strategy.head, first := first, second := second,
        enumerated := (Min.min first second, Max.max first second), value := Min.min first second }
) :=
CWE.EntityBehaviorExamples.all_pinned_head_available

theorem entity_behavior_all_constant_no_758 : (
∀ (value : Nat)
  (environment : CWE.EntityBehaviorProtocol.Environment) (request : CWE.EntityBehaviorProtocol.Request),
  ¬CWE.RelianceOnUnguaranteedBehavior
      (CWE.EntityBehaviorProtocol.relianceModel (CWE.EntityBehaviorProtocol.Program.constant value) environment request)
      ()
) :=
CWE.EntityBehaviorExamples.all_constant_no_758

theorem entity_behavior_all_constant_no_functions : (
∀ (value : Nat)
  (environment : CWE.EntityBehaviorProtocol.Environment) (request : CWE.EntityBehaviorProtocol.Request),
  ¬CWE.UseOfFunctionWithInconsistentImplementations
        (CWE.EntityBehaviorProtocol.evolutionModel (CWE.EntityBehaviorProtocol.Program.constant value) environment
          request)
        () ∧
    ¬CWE.UseOfObsoleteFunction
        (CWE.EntityBehaviorProtocol.evolutionModel (CWE.EntityBehaviorProtocol.Program.constant value) environment
          request)
        ()
) :=
CWE.EntityBehaviorExamples.all_constant_no_functions

theorem entity_behavior_all_rejected_no_758 : (
∀ (environment : CWE.EntityBehaviorProtocol.Environment)
  (request : CWE.EntityBehaviorProtocol.Request),
  ¬CWE.RelianceOnUnguaranteedBehavior
      (CWE.EntityBehaviorProtocol.relianceModel CWE.EntityBehaviorProtocol.Program.deny environment request) ()
) :=
CWE.EntityBehaviorExamples.all_rejected_no_758

theorem entity_behavior_all_rejected_no_functions : (
∀ (environment : CWE.EntityBehaviorProtocol.Environment)
  (request : CWE.EntityBehaviorProtocol.Request),
  ¬CWE.UseOfFunctionWithInconsistentImplementations
        (CWE.EntityBehaviorProtocol.evolutionModel CWE.EntityBehaviorProtocol.Program.deny environment request) () ∧
    ¬CWE.UseOfObsoleteFunction
        (CWE.EntityBehaviorProtocol.evolutionModel CWE.EntityBehaviorProtocol.Program.deny environment request) ()
) :=
CWE.EntityBehaviorExamples.all_rejected_no_functions

theorem entity_behavior_same_platform_contracts_exclude_474 : (
∀ (program : CWE.EntityBehaviorProtocol.Program)
  (request : CWE.EntityBehaviorProtocol.Request),
  ¬CWE.UseOfFunctionWithInconsistentImplementations
      (CWE.EntityBehaviorProtocol.evolutionModel program
        (let __src := CWE.EntityBehaviorExamples.pinned;
        { current := __src.current,
          deployments :=
            [CWE.EntityBehaviorProtocol.Platform.oldVersion, CWE.EntityBehaviorProtocol.Platform.newVersion],
          specifications := __src.specifications, minimumGuaranteed := __src.minimumGuaranteed })
        request)
      ()
) :=
CWE.EntityBehaviorExamples.same_platform_contracts_exclude_474

theorem entity_behavior_current_legacy_name_no_477 : (
CWE.EntityBehaviorProtocol.run
      (CWE.EntityBehaviorProtocol.Program.use
        (CWE.EntityBehaviorProtocol.Entity.api CWE.EntityBehaviorProtocol.Function.legacy)
        CWE.EntityBehaviorProtocol.Strategy.head)
      (Option.some CWE.EntityBehaviorExamples.portable) CWE.EntityBehaviorExamples.request =
    CWE.EntityBehaviorProtocol.Result.used
      (CWE.EntityBehaviorExamples.receipt
        (CWE.EntityBehaviorProtocol.Entity.api CWE.EntityBehaviorProtocol.Function.legacy)
        CWE.EntityBehaviorProtocol.Strategy.head) ∧
  ¬CWE.UseOfObsoleteFunction
      (CWE.EntityBehaviorProtocol.evolutionModel
        (CWE.EntityBehaviorProtocol.Program.use
          (CWE.EntityBehaviorProtocol.Entity.api CWE.EntityBehaviorProtocol.Function.legacy)
          CWE.EntityBehaviorProtocol.Strategy.head)
        CWE.EntityBehaviorExamples.portable CWE.EntityBehaviorExamples.request)
      ()
) :=
CWE.EntityBehaviorExamples.current_legacy_name_no_477

theorem entity_behavior_sorted_alternative_really_available : (
CWE.EntityBehaviorProtocol.run
    (CWE.EntityBehaviorProtocol.Program.use
      (CWE.EntityBehaviorProtocol.Entity.api CWE.EntityBehaviorProtocol.Function.enumerate)
      CWE.EntityBehaviorProtocol.Strategy.sorted)
    (Option.some
      (let __src := CWE.EntityBehaviorExamples.portable;
      { current := CWE.EntityBehaviorProtocol.Platform.newVersion, deployments := __src.deployments,
        specifications := __src.specifications, minimumGuaranteed := __src.minimumGuaranteed }))
    CWE.EntityBehaviorExamples.request =
  CWE.EntityBehaviorProtocol.Result.used
    { occurrence := 51, platform := CWE.EntityBehaviorProtocol.Platform.newVersion,
      entity := CWE.EntityBehaviorProtocol.Entity.api CWE.EntityBehaviorProtocol.Function.enumerate,
      strategy := CWE.EntityBehaviorProtocol.Strategy.sorted, first := 9, second := 2, enumerated := (9, 2),
      value := 2 }
) :=
CWE.EntityBehaviorExamples.sorted_alternative_really_available

theorem case_474_head_consumer_relies_on_deployment_order : (
open CWE CWE.EntityBehaviorProtocol CWE.EntityBehaviorExamples in
  let program := Program.use (.api .enumerate) .head
  UseOfFunctionWithInconsistentImplementations (evolutionModel program portable request) () ∧
    RelianceOnUnguaranteedBehavior (relianceModel program portable request) ()
) :=
⟨CWE.EntityBehaviorExamples.actual_474, CWE.EntityBehaviorExamples.actual_758⟩

theorem case_474_order_independent_consumption_with_inconsistent_implementations : (
open CWE CWE.EntityBehaviorProtocol CWE.EntityBehaviorExamples in
  let program := Program.use (.api .enumerate) .sorted
  UseOfFunctionWithInconsistentImplementations (evolutionModel program portable request) () ∧
    ¬ RelianceOnUnguaranteedBehavior (relianceModel program portable request) ()
) :=
⟨CWE.EntityBehaviorExamples.sorted_474, CWE.EntityBehaviorExamples.sorted_not_758⟩

end VulnologyTests.Proofs.EntityBehaviorExamples
