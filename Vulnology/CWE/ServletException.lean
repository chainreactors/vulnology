import Vulnology.Mod.ExceptionDispatch

namespace CWE

variable {Call Exception : Type}

/-- The dispatch boundary ends when this servlet invocation returns to the
container. A later container handler belongs to a different boundary. -/
def UncaughtExceptionInServlet (dispatch : ExceptionDispatch Call Exception)
    (servlet : Call → Prop) (call : Call) : Prop :=
  servlet call ∧ UncaughtException dispatch call

namespace ServletException

theorem to_uncaught {dispatch : ExceptionDispatch Call Exception} {servlet : Call → Prop} {call : Call}
    (h : UncaughtExceptionInServlet dispatch servlet call) : UncaughtException dispatch call := h.2

/-- The product-level statement quantifies over all invocations included in
scope. One exceptional exit suffices to refute complete catch coverage. -/
theorem coverage_iff (dispatch : ExceptionDispatch Call Exception) (servlet : Call → Prop) :
    (∀ c, servlet c → dispatch.inScope c → ∀ e, dispatch.thrown c = some e → dispatch.caught c e) ↔
      ¬ ∃ c, UncaughtExceptionInServlet dispatch servlet c := by
  constructor
  · rintro covered ⟨c, boundary, scope, e, raised, escaped⟩
    exact escaped (covered c boundary scope e raised)
  · intro safe c boundary scope e raised
    exact Classical.byContradiction fun escaped => safe ⟨c, boundary, scope, e, raised, escaped⟩

/-- A completed application invocation and its observed outgoing exception.
An exception in this field has already crossed the scope of its handlers. -/
structure Exit where
  servlet : Bool
  outgoing : Option String

def Exit.dispatch (e : Exit) : ExceptionDispatch Unit String where
  inScope _ := True
  thrown _ := e.outgoing
  caught _ _ := False

abbrev Exit.violation (e : Exit) := UncaughtExceptionInServlet e.dispatch (fun _ => e.servlet = true) ()

theorem Exit.violation_iff (e : Exit) : e.violation ↔ e.servlet = true ∧ e.outgoing.isSome = true := by
  cases e with
  | mk servlet outgoing =>
    cases outgoing <;> simp [Exit.violation, UncaughtExceptionInServlet, Exit.dispatch, UncaughtException]

instance (e : Exit) : Decidable e.violation := decidable_of_iff _ e.violation_iff.symm

theorem thread_exit (error : String) :
    let e : Exit := ⟨false, some error⟩
    UncaughtException e.dispatch () ∧ ¬ e.violation := by
  exact ⟨⟨trivial, error, rfl, id⟩, fun h => Bool.noConfusion h.1⟩

end ServletException
end CWE
