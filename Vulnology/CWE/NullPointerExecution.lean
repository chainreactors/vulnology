import Vulnology.CWE.NullPointerProtocol

/-! Actual dereference contexts are indexed by a closed canonical Program.
Returning a read label from an arbitrary function cannot create this evidence.
Calls, check decisions and the read's exact returned-value source are separate. -/
namespace CWE.NullPointerProtocol

structure ReadContext (program : Program) (environment : Environment) where
  trace : List Event
  before : State
  reachable : TransitionSystem.Runs (program.step environment) initial trace before
  request : Request
  execution : Read
  actual : (readWith program.readMode environment before request).2 = .read execution
  sameRequest : execution.request = request

abbrev ReadContext.model (context : ReadContext program environment) : PointerDereference Read Nullable where
  inScope := fun site => site = context.execution
  dereferences := fun site pointer => site = context.execution ∧ pointer = context.execution.pointer
  expectedValid := fun _ _ => True
  isNull := fun pointer => pointer = .null

/-- Missing observations never become NULL, a runtime fault, undefined or a
fabricated word. A known actual undefined/fault outcome is observable as such. -/
def observePointer (observed : Option Nullable) (history : List Failure) : Except Failure Nullable × List Failure :=
  match observed with
  | none => (.error .unknownPointer, history ++ [.unknownPointer])
  | some pointer => (.ok pointer, history)

def ReadContext.observeOutcome (context : ReadContext program environment)
    (observed : Option ReadOutcome) (history : List Failure) : Except Failure ReadOutcome × List Failure :=
  let result := match observed with
    | none => .error .unknownOutcome
    | some outcome => if outcome = context.execution.outcome then .ok outcome else .error .inconsistentOutcome
  (result, match result with | .ok _ => history | .error reason => history ++ [reason])

theorem checked_read_nonnull {environment state request execution}
    (actual : (read environment state request).2 = .read execution) : execution.pointer ≠ .null := by
  cases memory : state.heap with
  | none => simp [read, readWith, memory, refuse, record] at actual
  | some heap =>
    cases resolved : resolveOperand state request.operand with
    | error reason => simp [read, readWith, memory, resolved, refuse, record] at actual
    | ok operand =>
      rcases operand with ⟨pointer, source⟩
      cases pointer with
      | null => simp [read, readWith, memory, resolved, refuse, record] at actual
      | pointer pointer =>
        simp only [read, readWith, memory, resolved] at actual
        generalize TypedResourceProtocol.access environment.heap heap ⟨pointer, request.command⟩ = step at actual
        rcases step with ⟨next, result⟩
        cases result with
        | originated pointer => simp [refuse, record] at actual
        | casted converted => simp [refuse, record] at actual
        | released => simp [refuse, record] at actual
        | error reason => simp [refuse, record] at actual
        | accessed core =>
          cases outcome : core.outcome with
          | value word =>
            simp only [outcome, record] at actual
            cases actual
            intro impossible
            cases impossible
          | undefined =>
            simp only [outcome, record] at actual
            cases actual
            intro impossible
            cases impossible

theorem checked_context_excludes_nullPointerDereference
    (context : ReadContext program environment) (guards : program.readMode = .checked) (site : Read) :
    ¬ NullPointerDereference context.model site := by
  apply nonnullActualDereferences_exclude_nullPointerDereference
  intro pointer actual _
  rcases actual with ⟨_, samePointer⟩
  have performed : (read environment context.before context.request).2 = .read context.execution := by
    simpa only [guards] using context.actual
  exact samePointer ▸ checked_read_nonnull performed


/-- Whole-caller safety follows the actual checked read on every branch that
returns a read execution. Stopped/refused/error branches cannot supply one. -/
theorem checked_run_nonnull {environment state function command execution}
    (actual : (run checked environment state function command).2 = .read execution) :
    execution.pointer ≠ .null := by
  simp only [run, checked, Program.check] at actual
  split at actual
  · split at actual
    · simp [record] at actual
    · split at actual
      · split at actual
        · simp [record] at actual
        · exact checked_read_nonnull actual
      · simp_all [refuse, record]
      · simp [refuse, record] at actual
  · simp_all
  · simp [refuse, record] at actual

end CWE.NullPointerProtocol
