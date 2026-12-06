import Vulnology.Mod.OutcomeReporting

namespace CWE.StatusExamples

inductive Result where
  | complete
  | failed
  deriving DecidableEq

inductive Status where
  | ok
  | failure
  | retry
  | diagnostic
  deriving DecidableEq

inductive Behavior where
  | proceed
  | stop
  deriving DecidableEq

def accurate : Result → Status → Prop
  | .complete, status => status = .ok
  | .failed, status => status = .failure ∨ status = .retry

def response : Status → Behavior
  | .ok => .proceed
  | _ => .stop

def intended : Result → Behavior → Prop
  | .complete, behavior => behavior = .proceed
  | .failed, behavior => behavior = .stop

def repaired : Result → Status
  | .complete => .ok
  | .failed => .failure

structure Trace where
  status : Status
  action : Option Behavior
  deriving DecidableEq

/-- The trace records the report and the executed consumer action. -/
def execute (report : Result → Status) (result : Result) : Trace :=
  let status := report result
  ⟨status, some (response status)⟩

abbrev reporting (run : Result → Trace) : OutcomeReporting Result Result Status Behavior where
  inScope := fun _ => True
  executed := fun call result => call = result
  reported := fun call result status => call = result ∧ (run call).status = status
  accurate := fun _ => accurate
  consumed := fun call status behavior => (run call).status = status ∧ (run call).action = some behavior
  response := fun _ => response
  intended := fun _ => intended

theorem repaired_reports_truthfully (result) : accurate result (repaired result) := by
  cases result <;> simp [accurate, repaired]

theorem repaired_excludes_wrong_status (call) : ¬ WrongStatusCode (reporting (execute repaired)) call := by
  apply accurateReports_exclude_wrongStatusCode
  intro result status executed reported
  have same : call = result := executed
  have statusSame : repaired call = status := reported.2
  subst result
  subst status
  exact repaired_reports_truthfully call

theorem false_success_changes_action : WrongStatusCode (reporting (execute (fun _ => .ok))) .failed :=
  ⟨trivial, .failed, .ok, .proceed, .failure,
    rfl, ⟨rfl, rfl⟩, by simp [reporting, accurate], ⟨rfl, rfl⟩, rfl,
    by simp [reporting, intended], Or.inl rfl, rfl⟩

theorem false_failure_changes_action : WrongStatusCode (reporting (execute (fun _ => .failure))) .complete :=
  ⟨trivial, .complete, .failure, .stop, .ok,
    rfl, ⟨rfl, rfl⟩, by simp [reporting, accurate], ⟨rfl, rfl⟩, rfl,
    by simp [reporting, intended], rfl, rfl⟩

theorem accurate_retry_is_not_wrong_status : ¬ WrongStatusCode (reporting (execute (fun _ => .retry))) .failed := by
  apply accurateReports_exclude_wrongStatusCode
  intro result status executed reported
  have same : Result.failed = result := executed
  have statusSame : Status.retry = status := reported.2
  subst result
  subst status
  exact Or.inr rfl

theorem inaccurate_but_same_response :
    ¬ WrongStatusCode (reporting (execute (fun _ => .diagnostic))) .failed := by
  rintro ⟨_, result, status, behavior, _, executed, reported, _, consumed, _, wrong, _⟩
  have same : Result.failed = result := executed
  have statusSame : Status.diagnostic = status := reported.2
  have behaviorSame : some Behavior.stop = some behavior := consumed.2
  subst result
  subst status
  have equal := Option.some.inj behaviorSame
  subst behavior
  exact wrong rfl

def unconsumed (_ : Result) : Trace := ⟨.ok, none⟩

theorem report_alone_is_not_consumption : ¬ WrongStatusCode (reporting unconsumed) .failed := by
  intro h
  rcases wrongStatusCode_requires_actual_consumption h with ⟨_, _, _, impossible⟩
  cases impossible

def wrongConsumer (result : Result) : Trace := ⟨repaired result, some .proceed⟩

abbrev truthfulWrongConsumer : OutcomeReporting Result Result Status Behavior :=
  { reporting wrongConsumer with response := fun _ _ => .proceed }

theorem truthful_report_is_not_producer_error : ¬ WrongStatusCode truthfulWrongConsumer .failed := by
  apply accurateReports_exclude_wrongStatusCode
  intro result status executed reported
  have same : Result.failed = result := executed
  have statusSame : Status.failure = status := reported.2
  subst result
  subst status
  exact Or.inl rfl

theorem no_execution_no_attribution :
    ¬ WrongStatusCode { reporting (execute (fun _ => .ok)) with executed := fun _ _ => False } .failed := by
  rintro ⟨_, _, _, _, _, impossible, _⟩
  exact impossible

end CWE.StatusExamples
