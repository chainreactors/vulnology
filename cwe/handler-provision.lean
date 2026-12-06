/-! Independent handler obligations and positive evidence of provision.
Unknown selection/implementation is not known absence or positive safety. -/
namespace CWE

structure ApprovedHandlerBoundary (Component : Type u) (Case : Type v) where
  inScope : Component → Prop
  complete : Component → Prop
  possible : Component → Case → Prop
  required : Component → Case → Prop

structure HandlerProvision (Component : Type u) (Case : Type v) (Handler : Type w) where
  boundary : ApprovedHandlerBoundary Component Case
  available : Component → Case → Option (Option Handler)
  implemented : Component → Handler → Option Bool

variable {Component : Type u} {Case : Type v} {Handler : Type w}

abbrev KnownMissingHandlerAt (m : HandlerProvision Component Case Handler)
    (component : Component) (event : Case) : Prop :=
  m.available component event = some none ∨
  ∃ handler, m.available component event = some (some handler) ∧
    m.implemented component handler = some false

/-- All obligations come from an approved boundary, independently of the
current handlers. The nonempty witness belongs to the positive certificate;
it is not a premise of the weakness definition. -/
abbrev ProvidedAllRequired (m : HandlerProvision Component Case Handler)
    (component : Component) : Prop :=
  m.boundary.inScope component ∧ m.boundary.complete component ∧
  (∃ event, m.boundary.possible component event ∧ m.boundary.required component event) ∧
  ∀ event, m.boundary.possible component event → m.boundary.required component event →
    ∃ handler, m.available component event = some (some handler) ∧
      m.implemented component handler = some true

end CWE
