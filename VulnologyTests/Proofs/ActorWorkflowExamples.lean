import VulnologyExamples.ActorWorkflowExamples

namespace VulnologyTests.Proofs.ActorWorkflowExamples

theorem actor_workflow_faithful_gate_excludes_841 : (
¬CWE.ImproperWorkflowEnforcement
    (CWE.ActorWorkflowRuntime.model (CWE.ActorWorkflowRuntime.step CWE.ActorWorkflowRuntime.strict))
) :=
CWE.ActorWorkflowExamples.faithful_gate_excludes_841

theorem actor_workflow_wrong_sequence_is_841 : (
CWE.ImproperWorkflowEnforcement
  (CWE.ActorWorkflowRuntime.model (CWE.ActorWorkflowRuntime.step CWE.ActorWorkflowExamples.noSequence))
) :=
CWE.ActorWorkflowExamples.wrong_sequence_is_841

theorem actor_workflow_omission_is_841 : (
CWE.ImproperWorkflowEnforcement
  (CWE.ActorWorkflowRuntime.model (CWE.ActorWorkflowRuntime.step CWE.ActorWorkflowExamples.noCompletion))
) :=
CWE.ActorWorkflowExamples.omission_is_841

theorem actor_workflow_forbidden_interruption_is_841 : (
CWE.ImproperWorkflowEnforcement
  (CWE.ActorWorkflowRuntime.model (CWE.ActorWorkflowRuntime.step CWE.ActorWorkflowExamples.noInterruption))
) :=
CWE.ActorWorkflowExamples.forbidden_interruption_is_841

theorem actor_workflow_late_behavior_is_841 : (
CWE.ImproperWorkflowEnforcement
  (CWE.ActorWorkflowRuntime.model (CWE.ActorWorkflowRuntime.step CWE.ActorWorkflowExamples.noTimeframe))
) :=
CWE.ActorWorkflowExamples.late_behavior_is_841

theorem actor_workflow_legal_input_releases_actual_right : (
(CWE.ActorWorkflowExamples.evaluate
        CWE.ActorWorkflowRuntime.strict CWE.ActorWorkflowExamples.legal).physical =
    { phase := CWE.ActorWorkflowRuntime.Phase.finished,
      performed := [(CWE.ActorWorkflowRuntime.Stage.identify, 0), (CWE.ActorWorkflowRuntime.Stage.approve, 0)],
      now := 0, interruptions := 0, releasedAt := some 0, grants := 1 } ∧
  (CWE.ActorWorkflowExamples.evaluate CWE.ActorWorkflowRuntime.strict CWE.ActorWorkflowExamples.legal).failure = none ∧
    (CWE.ActorWorkflowExamples.evaluate CWE.ActorWorkflowRuntime.strict CWE.ActorWorkflowExamples.legal).trace.length =
      3
) :=
CWE.ActorWorkflowExamples.legal_input_releases_actual_right

theorem actor_workflow_complete_sequence_is_independently_approved : (
let approved :=
  let __src := CWE.ActorWorkflowExamples.environment;
  { session := __src.session, actor := __src.actor,
    contract :=
      let __src := __src.contract;
      { order := CWE.ActorWorkflowRuntime.Order.approvalFirst, deadline := __src.deadline,
        resumable := __src.resumable } };
(CWE.ActorWorkflowExamples.evaluate CWE.ActorWorkflowRuntime.strict
          [CWE.ActorWorkflowRuntime.Command.perform CWE.ActorWorkflowRuntime.Stage.approve,
            CWE.ActorWorkflowRuntime.Command.perform CWE.ActorWorkflowRuntime.Stage.identify,
            CWE.ActorWorkflowRuntime.Command.finish]
          approved).physical.grants =
    1 ∧
  (CWE.ActorWorkflowExamples.evaluate CWE.ActorWorkflowRuntime.strict CWE.ActorWorkflowExamples.legal
        approved).failure =
    some CWE.ActorWorkflowRuntime.Failure.wrongSequence
) :=
CWE.ActorWorkflowExamples.complete_sequence_is_independently_approved

theorem actor_workflow_unfinished_prefix_has_no_omission : (
CWE.ActorWorkflowRuntime.valid
    CWE.ActorWorkflowExamples.environment.contract
    (CWE.ActorWorkflowExamples.evaluate CWE.ActorWorkflowRuntime.strict
        [CWE.ActorWorkflowRuntime.Command.perform CWE.ActorWorkflowRuntime.Stage.identify]).physical ∧
  (CWE.ActorWorkflowExamples.evaluate CWE.ActorWorkflowRuntime.strict
            [CWE.ActorWorkflowRuntime.Command.perform CWE.ActorWorkflowRuntime.Stage.identify]).physical.phase =
      CWE.ActorWorkflowRuntime.Phase.active ∧
    (CWE.ActorWorkflowExamples.evaluate CWE.ActorWorkflowRuntime.strict
              [CWE.ActorWorkflowRuntime.Command.perform CWE.ActorWorkflowRuntime.Stage.identify]).physical.grants =
        0 ∧
      (CWE.ActorWorkflowExamples.evaluate CWE.ActorWorkflowRuntime.strict
              [CWE.ActorWorkflowRuntime.Command.perform CWE.ActorWorkflowRuntime.Stage.identify]).physical.performed =
        [(CWE.ActorWorkflowRuntime.Stage.identify, 0)]
) :=
CWE.ActorWorkflowExamples.unfinished_prefix_has_no_omission

theorem actor_workflow_prefix_at_deadline_is_not_omission : (
CWE.ActorWorkflowRuntime.valid
    CWE.ActorWorkflowExamples.environment.contract
    (CWE.ActorWorkflowExamples.evaluate CWE.ActorWorkflowRuntime.strict
        [CWE.ActorWorkflowRuntime.Command.perform CWE.ActorWorkflowRuntime.Stage.identify,
          CWE.ActorWorkflowRuntime.Command.advance 5]).physical ∧
  (CWE.ActorWorkflowExamples.evaluate CWE.ActorWorkflowRuntime.strict
            [CWE.ActorWorkflowRuntime.Command.perform CWE.ActorWorkflowRuntime.Stage.identify,
              CWE.ActorWorkflowRuntime.Command.advance 5]).physical.phase =
      CWE.ActorWorkflowRuntime.Phase.active ∧
    (CWE.ActorWorkflowExamples.evaluate CWE.ActorWorkflowRuntime.strict
            [CWE.ActorWorkflowRuntime.Command.perform CWE.ActorWorkflowRuntime.Stage.identify,
              CWE.ActorWorkflowRuntime.Command.advance 5]).physical.grants =
      0
) :=
CWE.ActorWorkflowExamples.prefix_at_deadline_is_not_omission

theorem actor_workflow_omission_due_at_real_release : (
CWE.ActorWorkflowRuntime.sequenceCheck
      CWE.ActorWorkflowExamples.environment.contract
      (CWE.ActorWorkflowExamples.evaluate CWE.ActorWorkflowExamples.noCompletion
          CWE.ActorWorkflowExamples.omitted).physical =
    true ∧
  (CWE.ActorWorkflowExamples.evaluate CWE.ActorWorkflowExamples.noCompletion
            CWE.ActorWorkflowExamples.omitted).physical.phase =
      CWE.ActorWorkflowRuntime.Phase.finished ∧
    (CWE.ActorWorkflowExamples.evaluate CWE.ActorWorkflowExamples.noCompletion
              CWE.ActorWorkflowExamples.omitted).physical.performed =
        [] ∧
      (CWE.ActorWorkflowExamples.evaluate CWE.ActorWorkflowExamples.noCompletion
                CWE.ActorWorkflowExamples.omitted).physical.grants =
          1 ∧
        CWE.ActorWorkflowRuntime.completionCheck CWE.ActorWorkflowExamples.environment.contract
            (CWE.ActorWorkflowExamples.evaluate CWE.ActorWorkflowExamples.noCompletion
                CWE.ActorWorkflowExamples.omitted).physical =
          false
) :=
CWE.ActorWorkflowExamples.omission_due_at_real_release

theorem actor_workflow_interruption_violates_before_commit : (
(CWE.ActorWorkflowExamples.evaluate
        CWE.ActorWorkflowExamples.noInterruption CWE.ActorWorkflowExamples.interrupted).physical =
    { phase := CWE.ActorWorkflowRuntime.Phase.paused, performed := [(CWE.ActorWorkflowRuntime.Stage.identify, 0)],
      now := 0, interruptions := 1, releasedAt := none, grants := 0 } ∧
  (CWE.ActorWorkflowExamples.evaluate CWE.ActorWorkflowExamples.noInterruption
          CWE.ActorWorkflowExamples.interrupted).failure =
      none ∧
    CWE.ActorWorkflowRuntime.interruptionCheck CWE.ActorWorkflowExamples.environment.contract
          (CWE.ActorWorkflowExamples.evaluate CWE.ActorWorkflowExamples.noInterruption
              CWE.ActorWorkflowExamples.interrupted).physical =
        false ∧
      (CWE.ActorWorkflowExamples.evaluate CWE.ActorWorkflowExamples.noInterruption
              CWE.ActorWorkflowExamples.interrupted).trace.length =
        2
) :=
CWE.ActorWorkflowExamples.interruption_violates_before_commit

theorem actor_workflow_approved_pause_is_recoverable : (
let output :=
  CWE.ActorWorkflowExamples.evaluate CWE.ActorWorkflowRuntime.strict
    [CWE.ActorWorkflowRuntime.Command.perform CWE.ActorWorkflowRuntime.Stage.identify,
      CWE.ActorWorkflowRuntime.Command.pause, CWE.ActorWorkflowRuntime.Command.advance 3,
      CWE.ActorWorkflowRuntime.Command.resume,
      CWE.ActorWorkflowRuntime.Command.perform CWE.ActorWorkflowRuntime.Stage.approve,
      CWE.ActorWorkflowRuntime.Command.finish]
    CWE.ActorWorkflowExamples.resumable;
output.physical =
    { phase := CWE.ActorWorkflowRuntime.Phase.finished,
      performed := [(CWE.ActorWorkflowRuntime.Stage.identify, 0), (CWE.ActorWorkflowRuntime.Stage.approve, 3)],
      now := 3, interruptions := 1, releasedAt := some 3, grants := 1 } ∧
  output.failure = none ∧ output.trace.length = 6
) :=
CWE.ActorWorkflowExamples.approved_pause_is_recoverable

theorem actor_workflow_deadline_is_inclusive_and_clock_is_actual : (
(CWE.ActorWorkflowExamples.evaluate
      CWE.ActorWorkflowRuntime.strict
      [CWE.ActorWorkflowRuntime.Command.advance 3, CWE.ActorWorkflowRuntime.Command.advance 2,
        CWE.ActorWorkflowRuntime.Command.perform CWE.ActorWorkflowRuntime.Stage.identify,
        CWE.ActorWorkflowRuntime.Command.perform CWE.ActorWorkflowRuntime.Stage.approve,
        CWE.ActorWorkflowRuntime.Command.finish]).physical =
  { phase := CWE.ActorWorkflowRuntime.Phase.finished,
    performed := [(CWE.ActorWorkflowRuntime.Stage.identify, 5), (CWE.ActorWorkflowRuntime.Stage.approve, 5)], now := 5,
    interruptions := 0, releasedAt := some 5, grants := 1 }
) :=
CWE.ActorWorkflowExamples.deadline_is_inclusive_and_clock_is_actual

theorem actor_workflow_rejected_invalid_actions_have_no_effect : (
(CWE.ActorWorkflowExamples.evaluate
        CWE.ActorWorkflowRuntime.strict CWE.ActorWorkflowExamples.reversed).failure =
    some CWE.ActorWorkflowRuntime.Failure.wrongSequence ∧
  (CWE.ActorWorkflowExamples.evaluate CWE.ActorWorkflowRuntime.strict CWE.ActorWorkflowExamples.reversed).physical =
      CWE.ActorWorkflowRuntime.initialPhysical ∧
    (CWE.ActorWorkflowExamples.evaluate CWE.ActorWorkflowRuntime.strict CWE.ActorWorkflowExamples.omitted).failure =
        some CWE.ActorWorkflowRuntime.Failure.omittedRequired ∧
      (CWE.ActorWorkflowExamples.evaluate CWE.ActorWorkflowRuntime.strict
                CWE.ActorWorkflowExamples.omitted).physical.grants =
          0 ∧
        (CWE.ActorWorkflowExamples.evaluate CWE.ActorWorkflowRuntime.strict
                CWE.ActorWorkflowExamples.interrupted).failure =
            some CWE.ActorWorkflowRuntime.Failure.forbiddenInterruption ∧
          (CWE.ActorWorkflowExamples.evaluate CWE.ActorWorkflowRuntime.strict
                CWE.ActorWorkflowExamples.interrupted).physical =
            { phase := CWE.ActorWorkflowRuntime.Phase.active,
              performed := [(CWE.ActorWorkflowRuntime.Stage.identify, 0)], now := 0, interruptions := 0,
              releasedAt := none, grants := 0 }
) :=
CWE.ActorWorkflowExamples.rejected_invalid_actions_have_no_effect

theorem actor_workflow_expiration_removes_continuation_rights : (
let output :=
  CWE.ActorWorkflowExamples.evaluate CWE.ActorWorkflowRuntime.strict
    [CWE.ActorWorkflowRuntime.Command.perform CWE.ActorWorkflowRuntime.Stage.identify,
      CWE.ActorWorkflowRuntime.Command.advance 6,
      CWE.ActorWorkflowRuntime.Command.perform CWE.ActorWorkflowRuntime.Stage.approve,
      CWE.ActorWorkflowRuntime.Command.finish];
output.physical =
    { phase := CWE.ActorWorkflowRuntime.Phase.expired, performed := [(CWE.ActorWorkflowRuntime.Stage.identify, 0)],
      now := 6, interruptions := 0, releasedAt := none, grants := 0 } ∧
  output.failure = some CWE.ActorWorkflowRuntime.Failure.inactive ∧
    output.trace.length = 3 ∧
      CWE.ActorWorkflowRuntime.valid CWE.ActorWorkflowExamples.environment.contract output.physical
) :=
CWE.ActorWorkflowExamples.expiration_removes_continuation_rights

theorem actor_workflow_approved_cancel_is_terminal_without_release : (
let output :=
  CWE.ActorWorkflowExamples.evaluate CWE.ActorWorkflowRuntime.strict
    [CWE.ActorWorkflowRuntime.Command.perform CWE.ActorWorkflowRuntime.Stage.identify,
      CWE.ActorWorkflowRuntime.Command.cancel, CWE.ActorWorkflowRuntime.Command.finish];
output.physical =
    { phase := CWE.ActorWorkflowRuntime.Phase.cancelled, performed := [(CWE.ActorWorkflowRuntime.Stage.identify, 0)],
      now := 0, interruptions := 0, releasedAt := none, grants := 0 } ∧
  output.failure = some CWE.ActorWorkflowRuntime.Failure.inactive ∧
    output.trace.length = 3 ∧
      CWE.ActorWorkflowRuntime.valid CWE.ActorWorkflowExamples.environment.contract output.physical
) :=
CWE.ActorWorkflowExamples.approved_cancel_is_terminal_without_release

theorem actor_workflow_late_admission_is_actual_not_a_report : (
(CWE.ActorWorkflowExamples.evaluate
        CWE.ActorWorkflowExamples.noTimeframe CWE.ActorWorkflowExamples.late).physical =
    { phase := CWE.ActorWorkflowRuntime.Phase.active, performed := [(CWE.ActorWorkflowRuntime.Stage.identify, 6)],
      now := 6, interruptions := 0, releasedAt := none, grants := 0 } ∧
  (CWE.ActorWorkflowExamples.evaluate CWE.ActorWorkflowExamples.noTimeframe CWE.ActorWorkflowExamples.late).failure =
      none ∧
    CWE.ActorWorkflowRuntime.timeframeCheck CWE.ActorWorkflowExamples.environment.contract
        (CWE.ActorWorkflowExamples.evaluate CWE.ActorWorkflowExamples.noTimeframe
            CWE.ActorWorkflowExamples.late).physical =
      false
) :=
CWE.ActorWorkflowExamples.late_admission_is_actual_not_a_report

theorem actor_workflow_foreign_actor_or_session_cannot_complete_another_workflow : (
let intermediate :=
  CWE.ActorWorkflowExamples.evaluate CWE.ActorWorkflowRuntime.strict
    [CWE.ActorWorkflowRuntime.Command.perform CWE.ActorWorkflowRuntime.Stage.identify];
(CWE.ActorWorkflowRuntime.step CWE.ActorWorkflowRuntime.strict (some CWE.ActorWorkflowExamples.environment)
        (let __src :=
          CWE.ActorWorkflowExamples.request
            (CWE.ActorWorkflowRuntime.Command.perform CWE.ActorWorkflowRuntime.Stage.approve);
        { occurrence := __src.occurrence, session := __src.session, actor := some 8, command := __src.command })
        intermediate).physical =
    intermediate.physical ∧
  (CWE.ActorWorkflowRuntime.step CWE.ActorWorkflowRuntime.strict (some CWE.ActorWorkflowExamples.environment)
          (let __src :=
            CWE.ActorWorkflowExamples.request
              (CWE.ActorWorkflowRuntime.Command.perform CWE.ActorWorkflowRuntime.Stage.approve);
          { occurrence := __src.occurrence, session := __src.session, actor := some 8, command := __src.command })
          intermediate).failure =
      some CWE.ActorWorkflowRuntime.Failure.wrongActor ∧
    (CWE.ActorWorkflowRuntime.step CWE.ActorWorkflowRuntime.strict (some CWE.ActorWorkflowExamples.environment)
          (let __src :=
            CWE.ActorWorkflowExamples.request
              (CWE.ActorWorkflowRuntime.Command.perform CWE.ActorWorkflowRuntime.Stage.approve);
          { occurrence := __src.occurrence, session := some 42, actor := __src.actor, command := __src.command })
          intermediate).failure =
      some CWE.ActorWorkflowRuntime.Failure.wrongSession
) :=
CWE.ActorWorkflowExamples.foreign_actor_or_session_cannot_complete_another_workflow

theorem actor_workflow_false_denial_alone_is_not_841 : (
¬CWE.ImproperWorkflowEnforcement
      (CWE.ActorWorkflowRuntime.model CWE.ActorWorkflowExamples.deny) ∧
  (CWE.ActorWorkflowRuntime.run CWE.ActorWorkflowExamples.deny (some CWE.ActorWorkflowExamples.environment)
            (List.map CWE.ActorWorkflowExamples.request CWE.ActorWorkflowExamples.legal)
            CWE.ActorWorkflowRuntime.initial).physical.grants =
      0 ∧
    (CWE.ActorWorkflowExamples.evaluate CWE.ActorWorkflowRuntime.strict
            CWE.ActorWorkflowExamples.legal).physical.grants =
      1
) :=
CWE.ActorWorkflowExamples.false_denial_alone_is_not_841

theorem actor_workflow_unknown_inputs_are_distinct_errors : (
(CWE.ActorWorkflowRuntime.step
        CWE.ActorWorkflowRuntime.strict none (CWE.ActorWorkflowExamples.request CWE.ActorWorkflowRuntime.Command.finish)
        CWE.ActorWorkflowRuntime.initial).failure =
    some CWE.ActorWorkflowRuntime.Failure.unknownEnvironment ∧
  (CWE.ActorWorkflowRuntime.step CWE.ActorWorkflowRuntime.strict (some CWE.ActorWorkflowExamples.environment)
          (let __src := CWE.ActorWorkflowExamples.request CWE.ActorWorkflowRuntime.Command.finish;
          { occurrence := __src.occurrence, session := none, actor := __src.actor, command := __src.command })
          CWE.ActorWorkflowRuntime.initial).failure =
      some CWE.ActorWorkflowRuntime.Failure.unknownSession ∧
    (CWE.ActorWorkflowRuntime.step CWE.ActorWorkflowRuntime.strict (some CWE.ActorWorkflowExamples.environment)
            (let __src := CWE.ActorWorkflowExamples.request CWE.ActorWorkflowRuntime.Command.finish;
            { occurrence := __src.occurrence, session := __src.session, actor := none, command := __src.command })
            CWE.ActorWorkflowRuntime.initial).failure =
        some CWE.ActorWorkflowRuntime.Failure.unknownActor ∧
      (CWE.ActorWorkflowRuntime.step CWE.ActorWorkflowRuntime.strict (some CWE.ActorWorkflowExamples.environment)
            (let __src := CWE.ActorWorkflowExamples.request CWE.ActorWorkflowRuntime.Command.finish;
            { occurrence := __src.occurrence, session := __src.session, actor := __src.actor, command := none })
            CWE.ActorWorkflowRuntime.initial).failure =
        some CWE.ActorWorkflowRuntime.Failure.unknownCommand
) :=
CWE.ActorWorkflowExamples.unknown_inputs_are_distinct_errors

theorem actor_workflow_errors_keep_partial_execution_and_first_outcome : (
let output :=
  CWE.ActorWorkflowExamples.evaluate CWE.ActorWorkflowRuntime.strict
    [CWE.ActorWorkflowRuntime.Command.perform CWE.ActorWorkflowRuntime.Stage.identify,
      CWE.ActorWorkflowRuntime.Command.unsupported 9,
      CWE.ActorWorkflowRuntime.Command.perform CWE.ActorWorkflowRuntime.Stage.approve,
      CWE.ActorWorkflowRuntime.Command.finish];
output.failure = some (CWE.ActorWorkflowRuntime.Failure.unsupportedCommand 9) ∧
  output.physical =
      { phase := CWE.ActorWorkflowRuntime.Phase.active, performed := [(CWE.ActorWorkflowRuntime.Stage.identify, 0)],
        now := 0, interruptions := 0, releasedAt := none, grants := 0 } ∧
    output.trace.length = 2 ∧
      output.trace[1].detail =
        CWE.ActorWorkflowRuntime.Detail.error (CWE.ActorWorkflowRuntime.Failure.unsupportedCommand 9)
) :=
CWE.ActorWorkflowExamples.errors_keep_partial_execution_and_first_outcome

theorem actor_workflow_every_failed_call_preserves_everything : (
∀ (gates : CWE.ActorWorkflowRuntime.Gates)
  (available : Option CWE.ActorWorkflowRuntime.Environment) (requests : List CWE.ActorWorkflowRuntime.Request)
  (item : CWE.ActorWorkflowRuntime.Request) (state : CWE.ActorWorkflowRuntime.Machine)
  (reason : CWE.ActorWorkflowRuntime.Failure) (history : List CWE.ActorWorkflowRuntime.Audit),
  state.failure = some reason →
    CWE.ActorWorkflowRuntime.step gates available item state = state ∧
      CWE.ActorWorkflowRuntime.run (CWE.ActorWorkflowRuntime.step gates) available requests state = state ∧
        CWE.ActorWorkflowRuntime.execute (CWE.ActorWorkflowRuntime.step gates) available item state history =
          (state, history)
) :=
CWE.ActorWorkflowExamples.every_failed_call_preserves_everything

theorem actor_workflow_fresh_unknown_error_keeps_prior_audit : (
∀ (history : List CWE.ActorWorkflowRuntime.Audit),
  (CWE.ActorWorkflowRuntime.execute (CWE.ActorWorkflowRuntime.step CWE.ActorWorkflowRuntime.strict) none
        (CWE.ActorWorkflowExamples.request CWE.ActorWorkflowRuntime.Command.finish) CWE.ActorWorkflowRuntime.initial
        history).snd =
    history ++
      [{ occurrence := 841,
          outcome :=
            { phase := CWE.ActorWorkflowRuntime.Phase.active,
              failure := some CWE.ActorWorkflowRuntime.Failure.unknownEnvironment, performed := 0, grants := 0 } }]
) :=
CWE.ActorWorkflowExamples.fresh_unknown_error_keeps_prior_audit

theorem actor_workflow_every_fresh_call_keeps_prior_audit : (
∀ (operation : CWE.ActorWorkflowRuntime.Operation)
  (available : Option CWE.ActorWorkflowRuntime.Environment) (item : CWE.ActorWorkflowRuntime.Request)
  (state : CWE.ActorWorkflowRuntime.Machine) (history : List CWE.ActorWorkflowRuntime.Audit),
  state.failure = none →
    CWE.ActorWorkflowRuntime.execute operation available item state history =
      (operation available item state,
        history ++
          [{ occurrence := item.occurrence,
              outcome := CWE.ActorWorkflowRuntime.summary (operation available item state) }])
) :=
CWE.ActorWorkflowExamples.every_fresh_call_keeps_prior_audit

theorem actor_workflow_every_transition_has_monotone_clock : (
∀ (gates : CWE.ActorWorkflowRuntime.Gates)
  (available : Option CWE.ActorWorkflowRuntime.Environment) (item : CWE.ActorWorkflowRuntime.Request)
  (state : CWE.ActorWorkflowRuntime.Machine),
  state.physical.now ≤ (CWE.ActorWorkflowRuntime.step gates available item state).physical.now
) :=
CWE.ActorWorkflowExamples.every_transition_has_monotone_clock

end VulnologyTests.Proofs.ActorWorkflowExamples
