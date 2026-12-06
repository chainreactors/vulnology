import Vulnology.CWE.SessionProtocol

/-! Transition closure of effective invalidation. This proof-only extension
reuses the frozen server handler and TransitionSystem; it adds no runtime
operation, policy fallback or alternate source interpretation. -/
namespace CWE.SessionTraces

open SessionProtocol

theorem inactive_step (state : SessionProtocol.State) (session : Session) (action : Action)
    (current : state.current = some session) (inactive : session.active = false) :
    (handle state action).current = some session ∧
      (handle state action).protectedValue = state.protectedValue := by
  simp only [handle, handleWith, current]
  split
  · exact ⟨current, rfl⟩
  · split
    · exact ⟨current, rfl⟩
    · split
      · exact ⟨current, rfl⟩
      · have same : { session with active := false } = session := by
          cases session
          simp_all
        simp only [same, ite_self]
        cases action.command <;> simp [inactive, record]

/-- Uses the existing server transition relation, restricted to ordinary
handling actions. No action list can reactivate the same terminated session. -/
theorem inactive_trace (state : SessionProtocol.State) (session : Session)
    (trace : List Action) (final : SessionProtocol.State)
    (current : state.current = some session) (inactive : session.active = false)
    (execution : TransitionSystem.Runs
      (fun before action after => Step establish handle before (.action action) after)
      state trace final) :
    final.current = some session ∧ final.protectedValue = state.protectedValue ∧
      NoReadmission handle final session.id := by
  have preserved : final.current = some session ∧ final.protectedValue = state.protectedValue := by
    apply TransitionSystem.invariant (safe := fun next : SessionProtocol.State =>
      next.current = some session ∧ next.protectedValue = state.protectedValue)
      (s := state) (t := final) (events := trace) ?_ ⟨current, rfl⟩ execution
    intro before action after move safe
    change after = handle before action at move
    subst after
    have kept := inactive_step before session action safe.1 inactive
    exact ⟨kept.1, kept.2.trans safe.2⟩
  exact ⟨preserved.1, preserved.2, inactive_no_readmission final session preserved.1 inactive⟩

/-- Effective termination survives every finite sequence of accesses, ticks,
logout/revocation requests, wrong handles and rejected clock/snapshot actions.
Separate session creation or externally approved state replacement is outside
this handler-only transition relation. -/
theorem required_termination_survives_trace (state : SessionProtocol.State)
    (session : Session) (trigger : Action) (trace : List Action) (final : SessionProtocol.State)
    (current : state.current = some session) (ordered : state.clock ≤ trigger.moment)
    (snapshot : session.created ≤ session.lastActivity ∧ session.lastActivity ≤ state.clock)
    (required : session.Required trigger)
    (execution : TransitionSystem.Runs
      (fun before action after => Step establish handle before (.action action) after)
      (handle state trigger) trace final) :
    final.current = some { session with active := false } ∧
      final.protectedValue = (handle state trigger).protectedValue ∧
      NoReadmission handle final session.id := by
  exact inactive_trace (handle state trigger) { session with active := false } trace final
    (handle_required_terminates state session trigger current ordered snapshot required) rfl execution

end CWE.SessionTraces
