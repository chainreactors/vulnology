import VulnologyExamples.AssertionExamples

namespace VulnologyTests.Proofs.AssertionExamples

theorem assertion_abort_for_any_necessity_contract : (
∀ (necessity : CWE.AssertionProtocol.Necessity),
  CWE.ReachableAssertion
    (CWE.AssertionProtocol.model CWE.AssertionProtocol.step (CWE.AssertionExamples.environment necessity)
      CWE.AssertionProtocol.unsafeAbort CWE.AssertionExamples.physical 617)
    ()
) :=
CWE.AssertionExamples.abort_for_any_necessity_contract

theorem assertion_attacker_assertion_exits_application : (
CWE.AssertionProtocol.run
      (some CWE.AssertionProtocol.unsafeAbort) (some CWE.AssertionExamples.environment) CWE.AssertionExamples.request
      (CWE.AssertionProtocol.initial CWE.AssertionProtocol.unsafeAbort CWE.AssertionExamples.physical) =
    CWE.AssertionExamples.aborted ∧
  CWE.AssertionExamples.aborted.physical.alive = false ∧
    CWE.AssertionExamples.aborted.physical.sessions = [] ∧
      CWE.AssertionExamples.aborted.physical.started = 1 ∧
        CWE.AssertionExamples.aborted.physical.completed = 0 ∧
          CWE.AssertionExamples.aborted.pending = [CWE.AssertionProtocol.Command.complete] ∧
            CWE.AssertionExamples.aborted.trace.length = 2 ∧
              CWE.AssertionExamples.aborted.stop =
                some (CWE.AssertionProtocol.Stop.assertion 17 CWE.AssertionProtocol.Reaction.abort)
) :=
CWE.AssertionExamples.attacker_assertion_exits_application

theorem assertion_application_exit_is_not_waived_by_policy : (
CWE.ReachableAssertion
  (CWE.AssertionProtocol.model CWE.AssertionProtocol.step
    (CWE.AssertionExamples.environment CWE.AssertionExamples.permissive) CWE.AssertionProtocol.unsafeAbort
    CWE.AssertionExamples.physical 617)
  ()
) :=
CWE.AssertionExamples.application_exit_is_not_waived_by_policy

theorem assertion_collateral_disconnect_is_617 : (
CWE.ReachableAssertion
  (CWE.AssertionProtocol.model CWE.AssertionProtocol.step CWE.AssertionExamples.environment
    CWE.AssertionProtocol.unsafeDisconnect CWE.AssertionExamples.physical 617)
  ()
) :=
CWE.AssertionExamples.collateral_disconnect_is_617

theorem assertion_collateral_disconnect_is_real_nonexit_effect : (
CWE.AssertionProtocol.run
      (some CWE.AssertionProtocol.unsafeDisconnect) (some CWE.AssertionExamples.environment)
      CWE.AssertionExamples.request
      (CWE.AssertionProtocol.initial CWE.AssertionProtocol.unsafeDisconnect CWE.AssertionExamples.physical) =
    CWE.AssertionExamples.disconnected ∧
  CWE.AssertionExamples.disconnected.physical.alive = true ∧
    CWE.AssertionExamples.disconnected.physical.sessions = [] ∧
      CWE.AssertionExamples.disconnected.physical.completed = 0 ∧
        ¬CWE.AssertionProtocol.applicationExit (CWE.AssertionExamples.started CWE.AssertionProtocol.unsafeDisconnect)
              CWE.AssertionExamples.disconnected ∧
          CWE.AssertionProtocol.excessive CWE.AssertionExamples.environment
            (CWE.AssertionExamples.started CWE.AssertionProtocol.unsafeDisconnect) CWE.AssertionExamples.disconnected
) :=
CWE.AssertionExamples.collateral_disconnect_is_real_nonexit_effect

theorem assertion_repaired_no_617 : (
∀ (approved : CWE.AssertionProtocol.Environment)
  (before : CWE.AssertionProtocol.Physical) (occurrence : Nat),
  ¬CWE.ReachableAssertion
      (CWE.AssertionProtocol.model CWE.AssertionProtocol.step approved CWE.AssertionProtocol.repaired before occurrence)
      ()
) :=
CWE.AssertionExamples.repaired_no_617

theorem assertion_repaired_valid_input_completes : (
∀ (input : Nat),
  input ≠ 0 →
    let output :=
      CWE.AssertionProtocol.run (some CWE.AssertionProtocol.repaired) (some CWE.AssertionExamples.environment)
        { occurrence := 617, input := some input }
        (CWE.AssertionProtocol.initial CWE.AssertionProtocol.repaired CWE.AssertionExamples.physical);
    output.physical = { alive := true, sessions := [1, 2], started := 1, completed := 1, value := some (input + 1) } ∧
      output.stop = some CWE.AssertionProtocol.Stop.completed
) :=
CWE.AssertionExamples.repaired_valid_input_completes

theorem assertion_repaired_zero_rejects_only_request : (
let output :=
  CWE.AssertionProtocol.run (some CWE.AssertionProtocol.repaired) (some CWE.AssertionExamples.environment)
    CWE.AssertionExamples.request
    (CWE.AssertionProtocol.initial CWE.AssertionProtocol.repaired CWE.AssertionExamples.physical);
output.physical = { alive := true, sessions := [2], started := 1, completed := 0, value := none } ∧
  output.stop = some CWE.AssertionProtocol.Stop.rejected ∧
    output.pending = [CWE.AssertionProtocol.Command.complete] ∧ output.trace.length = 2
) :=
CWE.AssertionExamples.repaired_zero_rejects_only_request

theorem assertion_isolated_assertion_is_not_617 : (
¬CWE.ReachableAssertion
    (CWE.AssertionProtocol.model CWE.AssertionProtocol.step CWE.AssertionExamples.environment
      CWE.AssertionProtocol.isolated CWE.AssertionExamples.physical 617)
    ()
) :=
CWE.AssertionExamples.isolated_assertion_is_not_617

theorem assertion_isolated_assertion_preserves_other_connections : (
CWE.AssertionExamples.isolatedFailure.stop =
    some (CWE.AssertionProtocol.Stop.assertion 17 CWE.AssertionProtocol.Reaction.closeRequest) ∧
  CWE.AssertionExamples.isolatedFailure.physical.alive = true ∧
    CWE.AssertionExamples.isolatedFailure.physical.sessions = [2] ∧
      ¬CWE.AssertionProtocol.applicationExit (CWE.AssertionExamples.started CWE.AssertionProtocol.isolated)
            CWE.AssertionExamples.isolatedFailure ∧
        ¬CWE.AssertionProtocol.excessive CWE.AssertionExamples.environment
            (CWE.AssertionExamples.started CWE.AssertionProtocol.isolated) CWE.AssertionExamples.isolatedFailure
) :=
CWE.AssertionExamples.isolated_assertion_preserves_other_connections

theorem assertion_unreachable_assertion_is_not_617 : (
¬CWE.ReachableAssertion
    (CWE.AssertionProtocol.model CWE.AssertionProtocol.step CWE.AssertionExamples.environment
      CWE.AssertionProtocol.unreachable CWE.AssertionExamples.physical 617)
    ()
) :=
CWE.AssertionExamples.unreachable_assertion_is_not_617

theorem assertion_intentional_application_exit_is_not_assertion_failure : (
¬CWE.ReachableAssertion
      (CWE.AssertionProtocol.model CWE.AssertionProtocol.step CWE.AssertionExamples.environment
        CWE.AssertionProtocol.deliberate CWE.AssertionExamples.physical 617)
      () ∧
  (CWE.AssertionProtocol.run (some CWE.AssertionProtocol.deliberate) (some CWE.AssertionExamples.environment)
            CWE.AssertionExamples.request
            (CWE.AssertionProtocol.initial CWE.AssertionProtocol.deliberate
              CWE.AssertionExamples.physical)).physical.alive =
      false ∧
    (CWE.AssertionProtocol.run (some CWE.AssertionProtocol.deliberate) (some CWE.AssertionExamples.environment)
          CWE.AssertionExamples.request
          (CWE.AssertionProtocol.initial CWE.AssertionProtocol.deliberate CWE.AssertionExamples.physical)).stop =
      some CWE.AssertionProtocol.Stop.intentionalExit
) :=
CWE.AssertionExamples.intentional_application_exit_is_not_assertion_failure

theorem assertion_ordinary_error_is_not_assertion_failure : (
¬CWE.ReachableAssertion
      (CWE.AssertionProtocol.model CWE.AssertionProtocol.step CWE.AssertionExamples.environment
        CWE.AssertionProtocol.ordinaryError CWE.AssertionExamples.physical 617)
      () ∧
  (CWE.AssertionProtocol.run (some CWE.AssertionProtocol.ordinaryError) (some CWE.AssertionExamples.environment)
        CWE.AssertionExamples.request
        (CWE.AssertionProtocol.initial CWE.AssertionProtocol.ordinaryError CWE.AssertionExamples.physical)).stop =
    some (CWE.AssertionProtocol.Stop.error (CWE.AssertionProtocol.Failure.unsupportedCommand 9))
) :=
CWE.AssertionExamples.ordinary_error_is_not_assertion_failure

theorem assertion_internal_input_does_not_establish_attacker_trigger : (
let internal :=
  let __src := CWE.AssertionExamples.environment;
  { channel := CWE.AssertionProtocol.Channel.internal, domain := __src.domain, caller := __src.caller,
    necessity := __src.necessity };
¬CWE.ReachableAssertion
      (CWE.AssertionProtocol.model CWE.AssertionProtocol.step internal CWE.AssertionProtocol.unsafeAbort
        CWE.AssertionExamples.physical 617)
      () ∧
  (CWE.AssertionProtocol.run (some CWE.AssertionProtocol.unsafeAbort) (some internal) CWE.AssertionExamples.request
          (CWE.AssertionProtocol.initial CWE.AssertionProtocol.unsafeAbort
            CWE.AssertionExamples.physical)).physical.alive =
    false
) :=
CWE.AssertionExamples.internal_input_does_not_establish_attacker_trigger

theorem assertion_unknown_inputs_are_retained : (
(CWE.AssertionProtocol.run none
        (some CWE.AssertionExamples.environment) CWE.AssertionExamples.request
        (CWE.AssertionProtocol.initial CWE.AssertionProtocol.repaired CWE.AssertionExamples.physical)).stop =
    some (CWE.AssertionProtocol.Stop.error CWE.AssertionProtocol.Failure.missingProgram) ∧
  (CWE.AssertionProtocol.run (some CWE.AssertionProtocol.repaired) none CWE.AssertionExamples.request
          (CWE.AssertionProtocol.initial CWE.AssertionProtocol.repaired CWE.AssertionExamples.physical)).stop =
      some (CWE.AssertionProtocol.Stop.error CWE.AssertionProtocol.Failure.unknownEnvironment) ∧
    (CWE.AssertionProtocol.run (some CWE.AssertionProtocol.repaired) (some CWE.AssertionExamples.environment)
            { occurrence := 617, input := none }
            (CWE.AssertionProtocol.initial CWE.AssertionProtocol.repaired CWE.AssertionExamples.physical)).stop =
        some (CWE.AssertionProtocol.Stop.error CWE.AssertionProtocol.Failure.missingInput) ∧
      (CWE.AssertionProtocol.run (some CWE.AssertionProtocol.repaired)
            (some
              (let __src := CWE.AssertionExamples.environment;
              { channel := __src.channel, domain := CWE.BooleanExpressionProtocol.Domain.empty, caller := __src.caller,
                necessity := __src.necessity }))
            CWE.AssertionExamples.request
            (CWE.AssertionProtocol.initial CWE.AssertionProtocol.repaired CWE.AssertionExamples.physical)).stop =
        some (CWE.AssertionProtocol.Stop.error CWE.AssertionProtocol.Failure.unapprovedInput)
) :=
CWE.AssertionExamples.unknown_inputs_are_retained

theorem assertion_predicate_errors_preserve_partial_execution : (
let commands :=
  [CWE.AssertionProtocol.Command.start,
    CWE.AssertionProtocol.Command.assertion 17 CWE.BooleanExpressionProtocol.Syntax.unknown
      CWE.AssertionProtocol.Reaction.abort,
    CWE.AssertionProtocol.Command.complete];
let output :=
  CWE.AssertionProtocol.run (some commands) (some CWE.AssertionExamples.environment) CWE.AssertionExamples.request
    (CWE.AssertionProtocol.initial commands CWE.AssertionExamples.physical);
output.stop =
    some
      (CWE.AssertionProtocol.Stop.error
        (CWE.AssertionProtocol.Failure.predicate CWE.BooleanExpressionProtocol.Failure.unsupportedExpression)) ∧
  output.physical = { alive := true, sessions := [1, 2], started := 1, completed := 0, value := none } ∧
    output.pending = [CWE.AssertionProtocol.Command.complete] ∧ output.trace.length = 2
) :=
CWE.AssertionExamples.predicate_errors_preserve_partial_execution

theorem assertion_every_stopped_call_preserves_first_outcome : (
∀
  (program : Option (List CWE.AssertionProtocol.Command)) (available : Option CWE.AssertionProtocol.Environment)
  (request : CWE.AssertionProtocol.Request) (state : CWE.AssertionProtocol.Machine)
  (reason : CWE.AssertionProtocol.Stop) (history : List CWE.AssertionProtocol.Audit),
  state.stop = some reason →
    CWE.AssertionProtocol.step available request state = state ∧
      CWE.AssertionProtocol.run program available request state = state ∧
        CWE.AssertionProtocol.execute (CWE.AssertionProtocol.run program) available request state history =
          (state, history)
) :=
CWE.AssertionExamples.every_stopped_call_preserves_first_outcome

theorem assertion_resumed_assertion_does_not_erase_or_reattribute : (
∀ (history : List CWE.AssertionProtocol.Audit),
  CWE.AssertionProtocol.run none none { occurrence := 999, input := none } CWE.AssertionExamples.aborted =
      CWE.AssertionExamples.aborted ∧
    CWE.AssertionProtocol.execute (CWE.AssertionProtocol.run none) none { occurrence := 999, input := none }
          CWE.AssertionExamples.aborted history =
        (CWE.AssertionExamples.aborted, history) ∧
      CWE.AssertionExamples.aborted.trace.length = 2 ∧ CWE.AssertionExamples.aborted.trace[1].occurrence = 617
) :=
CWE.AssertionExamples.resumed_assertion_does_not_erase_or_reattribute

theorem assertion_fresh_unknown_error_keeps_audit : (
∀ (history : List CWE.AssertionProtocol.Audit),
  (CWE.AssertionProtocol.execute (CWE.AssertionProtocol.run (some CWE.AssertionProtocol.repaired)) none
        CWE.AssertionExamples.request
        (CWE.AssertionProtocol.initial CWE.AssertionProtocol.repaired CWE.AssertionExamples.physical) history).snd =
    history ++
      [{ occurrence := 617,
          outcome := CWE.AssertionProtocol.Summary.error CWE.AssertionProtocol.Failure.unknownEnvironment }]
) :=
CWE.AssertionExamples.fresh_unknown_error_keeps_audit

theorem assertion_every_fresh_call_keeps_audit : (
∀ (operation : CWE.AssertionProtocol.Operation)
  (available : Option CWE.AssertionProtocol.Environment) (request : CWE.AssertionProtocol.Request)
  (state : CWE.AssertionProtocol.Machine) (history : List CWE.AssertionProtocol.Audit),
  state.stop = none →
    CWE.AssertionProtocol.execute operation available request state history =
      (operation available request state,
        history ++
          [{ occurrence := request.occurrence,
              outcome := CWE.AssertionProtocol.summary (operation available request state) }])
) :=
CWE.AssertionExamples.every_fresh_call_keeps_audit

end VulnologyTests.Proofs.AssertionExamples
