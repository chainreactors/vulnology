import Vulnology.CWE.CredentialLifetimeModel
import Vulnology.CWE.CredentialLifetimeRuntime

namespace CWE.CredentialLifetimeInterpretation

open CredentialLifetimeInput CredentialLifetimeRuntime

/-- Only completed, admitted executions construct this fully known model.
The entire source result binds events to actual state updates. A report alone
does not supply an event, and a receive event supplies neither activation. -/
def model (known : Known) (observation : Observation) : CredentialLifetime Unit Key Nat where
  inScope _ := True
  generates _ key := key = known.key ∧ .generated key known.context.lifetime ∈ observation.events
  relies _ key := key = known.key ∧ .relied key known.context.lifetime ∈ observation.events
  period _ _ := known.context.period
  tooLong _ _ period := known.context.TooLong period

theorem defect_iff (known observation) :
    GenerationOfCredentialWithLongExpiration (model known observation) () ↔
      (.generated known.key known.context.lifetime ∈ observation.events ∨
        .relied known.key known.context.lifetime ∈ observation.events) ∧ known.context.Violates := by
  have violation : (known.context.period = none ∨
      ∃ period, known.context.period = some period ∧ known.context.TooLong period) ↔
      known.context.Violates := by
    cases known.context <;>
      simp [LifetimeContext.period, LifetimeContext.TooLong, LifetimeContext.Violates]
  constructor
  · rintro ⟨_, credential, active, excessive⟩
    refine ⟨?_, violation.mp excessive⟩
    rcases active with ⟨rfl, generated⟩ | ⟨rfl, relied⟩
    · exact Or.inl generated
    · exact Or.inr relied
  · rintro ⟨active, excessive⟩
    refine ⟨True.intro, known.key, ?_, violation.mpr excessive⟩
    exact active.elim (fun generated => Or.inl ⟨rfl, generated⟩) (fun relied => Or.inr ⟨rfl, relied⟩)

theorem no_events_excludes_1472 (known permitted report) :
    ¬ GenerationOfCredentialWithLongExpiration (model known ⟨permitted, [], report⟩) () := by
  rw [defect_iff]
  simp

theorem compliant_context_excludes_1472 (known observation) (valid : ¬ known.context.Violates) :
    ¬ GenerationOfCredentialWithLongExpiration (model known observation) () :=
  fun defect => valid ((defect_iff known observation).mp defect).2

theorem checked_execution_excludes_1472 (environment state request known observation)
    (completed : (evaluate .checked environment state request).2 = .completed known observation) :
    ¬ GenerationOfCredentialWithLongExpiration (model known observation) () := by
  cases admitted : admit environment request with
  | error failure => simp [evaluate, admitted] at completed
  | ok actual =>
    by_cases violates : actual.context.Violates
    · have same : actual = known ∧ Observation.mk false [] false = observation := by
        simpa [evaluate, admitted, allowed, publish, violates] using completed
      rcases same with ⟨rfl, rfl⟩
      exact no_events_excludes_1472 _ _ _
    · have same : actual = known := by
        cases operation : request.operation <;>
          simp [evaluate, admitted, allowed, publish, violates, applyOperation, operation] at completed <;>
          exact completed.1
      subst known
      exact compliant_context_excludes_1472 _ _ violates

theorem legal_operation_preserved (environment state request known)
    (admitted : admit environment request = .ok known) (valid : ¬ known.context.Violates) :
    (evaluate .checked environment state request).1 = (applyOperation request.operation state known).1 := by
  simp [evaluate, admitted, allowed, publish, valid]

theorem admission_error_preserves_evidence (program environment state request failure history)
    (failed : admit environment request = .error failure) :
    execute program environment state request history =
      ((state, .unavailable failure request), history ++ [⟨request.occurrence, .unavailable failure⟩]) := by
  simp [execute, evaluate, failed, AuditedEvaluation.record, summarize]

end CWE.CredentialLifetimeInterpretation
