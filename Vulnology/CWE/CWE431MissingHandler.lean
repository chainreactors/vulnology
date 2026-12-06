import Vulnology.Mod.ExceptionDispatch
import Vulnology.CWE.HandlerProvision

namespace CWE
variable {Component : Type u} {Case : Type v} {Handler : Type w}

abbrev MissingHandlerAt (m : HandlerProvision Component Case Handler)
    (component : Component) (event : Case) : Prop :=
  m.boundary.inScope component ∧
  m.boundary.possible component event ∧ m.boundary.required component event ∧
  KnownMissingHandlerAt m component event

abbrev MissingHandler (m : HandlerProvision Component Case Handler)
    (component : Component) : Prop := ∃ event, MissingHandlerAt m component event

theorem providedAllRequired_excludes_missingHandler
    {m : HandlerProvision Component Case Handler} {component : Component}
    (provided : ProvidedAllRequired m component) : ¬ MissingHandler m component := by
  rintro ⟨event, _, possible, required, missing⟩
  obtain ⟨handler, selected, implemented⟩ := provided.2.2.2 event possible required
  rcases missing with absent | ⟨other, selectedOther, unimplemented⟩
  · rw [selected] at absent
    cases absent
  · have same : handler = other := Option.some.inj (Option.some.inj (selected.symm.trans selectedOther))
    subst other
    rw [implemented] at unimplemented
    cases unimplemented

/-- Extended description: the actual thrown exception, missing provision and
uncaught result must belong to the same case and complete caller boundary.
A static missing handler alone supplies no actual throw or uncaught result. -/
abbrev ThrownMissingHandler {Call : Type x}
    (m : HandlerProvision Component Case Handler) (dispatch : ExceptionDispatch Call Case)
    (componentOf : Call → Component) (call : Call) : Prop :=
  dispatch.inScope call ∧ ∃ event, dispatch.thrown call = some event ∧
    MissingHandlerAt m (componentOf call) event ∧ ¬ dispatch.caught call event

theorem thrownMissingHandler_implies_missingHandler {Call : Type x}
    {m : HandlerProvision Component Case Handler} {dispatch : ExceptionDispatch Call Case}
    {componentOf : Call → Component} {call : Call}
    (missing : ThrownMissingHandler m dispatch componentOf call) :
    MissingHandler m (componentOf call) := by
  obtain ⟨_, event, _, absent, _⟩ := missing
  exact ⟨event, absent⟩

theorem thrownMissingHandler_implies_uncaughtException {Call : Type x}
    {m : HandlerProvision Component Case Handler} {dispatch : ExceptionDispatch Call Case}
    {componentOf : Call → Component} {call : Call}
    (missing : ThrownMissingHandler m dispatch componentOf call) :
    UncaughtException dispatch call := by
  obtain ⟨scope, event, thrown, _, uncaught⟩ := missing
  exact ⟨scope, event, thrown, uncaught⟩

end CWE
