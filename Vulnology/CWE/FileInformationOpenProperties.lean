import Vulnology.CWE.FileInformationRuntime

/-! The original lower open may append a handle and an event, but a real
successful result retains its original Store. This proof has no dependency on
information-flow interpretation or unrelated runtime properties. Every error
remains the original error; no caller-manufactured successful result is used. -/
namespace CWE.FileInformationRuntime

private theorem successful_open_perform_retains_original_store
    (policy : Policy) (actor : Nat) (before after : State)
    (path : Path) (number : Nat)
    (actual : perform false policy actor before (.open path number) = .ok after) :
    after.store = before.store := by
  cases resolved : resolve policy before.store path with
  | error reason =>
      simp [perform, resolved, bind, Except.bind, throw, throwThe,
        MonadExceptOf.throw] at actual
  | ok target =>
      cases authorized : authorize policy actor target.canonical .open with
      | error reason =>
          simp [perform, resolved, authorized, bind, Except.bind, throw,
            throwThe, MonadExceptOf.throw] at actual
      | ok checked =>
          cases checked
          cases duplicate : before.handles.any (fun handle => handle.number == number) with
          | true =>
              simp [perform, resolved, authorized, duplicate, bind, Except.bind,
                throw, throwThe, MonadExceptOf.throw] at actual
          | false =>
              simp only [perform, resolved, authorized, duplicate, bind,
                Except.bind, Bool.false_eq_true, if_false, pure, Except.pure] at actual
              cases actual
              rfl

/-- The premise is the complete original lower step, including real resolution,
authorization, duplicate-handle rejection and event validation. -/
theorem successful_open_step_retains_original_store
    (policy : Policy) (actor : Nat) (before after : State)
    (path : Path) (number : Nat)
    (actual : step false policy actor before (.open path number) = .ok after) :
    after.store = before.store := by
  cases performed : perform false policy actor before (.open path number) with
  | error reason => simp [step, performed] at actual
  | ok next =>
      have unchanged := successful_open_perform_retains_original_store
        policy actor before next path number performed
      cases validated : validateEvents policy actor next.trace with
      | error reason => simp [step, performed, validated] at actual
      | ok checked =>
          simp only [step, performed, validated, Bool.false_and,
            Bool.false_eq_true, if_false] at actual
          cases actual
          exact unchanged

end CWE.FileInformationRuntime
