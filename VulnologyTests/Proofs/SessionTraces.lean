import Vulnology.CWE.SessionTraces

namespace VulnologyTests.Proofs.SessionTraces

theorem session_required_termination_survives_trace : (
∀ (state : CWE.SessionProtocol.State)
  (session : CWE.SessionProtocol.Session) (trigger : CWE.SessionProtocol.Action)
  (trace : List CWE.SessionProtocol.Action) (final : CWE.SessionProtocol.State),
  state.current = Option.some session →
    state.clock ≤ trigger.moment →
      session.created ≤ session.lastActivity ∧ session.lastActivity ≤ state.clock →
        session.Required trigger →
          TransitionSystem.Runs
              (fun before action after =>
                CWE.SessionProtocol.Step CWE.SessionProtocol.establish CWE.SessionProtocol.handle before
                  (CWE.SessionProtocol.Event.action action) after)
              (CWE.SessionProtocol.handle state trigger) trace final →
            final.current =
                Option.some
                  { id := session.id, identity := session.identity, created := session.created,
                    lastActivity := session.lastActivity, timeouts := session.timeouts, active := Bool.false } ∧
              final.protectedValue = (CWE.SessionProtocol.handle state trigger).protectedValue ∧
                CWE.SessionProtocol.NoReadmission CWE.SessionProtocol.handle final session.id
) :=
@CWE.SessionTraces.required_termination_survives_trace

end VulnologyTests.Proofs.SessionTraces
