import Vulnology.CWE.InteractionWeaknesses

namespace CWE.HTTPMethod

/-- Either the method itself or separately verified handler behavior can
justify a read-only classification. A guard may credit more than one basis. -/
inductive Basis where | verb | handler deriving DecidableEq
inductive Effect where | readOnly | changes deriving DecidableEq
inductive Role where | guard | handler deriving DecidableEq

/-- A route can include the resource, handler version and request context.
The scope is the URI namespace of this particular server protection rule.
Crediting a basis means that basis is sufficient for the guard's decision. -/
structure Protection (Route : Type) where
  inScope : Route → Prop
  certifiesReadOnly : Route → String → Basis → Prop

def _root_.CWE.TrustingHTTPPermissionMethods (m : Protection R) : Prop :=
  (∃ r, m.inScope r) ∧ ∀ r, m.inScope r → m.certifiesReadOnly r "GET" .verb

theorem independent {m : Protection R}
    (checked : ∀ r, m.inScope r → ¬ m.certifiesReadOnly r "GET" .verb) :
    ¬ TrustingHTTPPermissionMethods m := by
  rintro ⟨⟨r, scope⟩, trusts⟩
  exact checked r scope (trusts r scope)

/-- The guard's interpretation and the effect on the associated resource
are observed separately. An action and its approved contract concern
the same route. Auxiliary effects such as access logging are outside it. -/
structure Dispatch (Route Action : Type) where
  observedEffect : Route → Option Effect
  produced : Route → Action → Prop
  becauseOfMethod : Route → Action → Prop
  correct : Route → Action → Prop

def Dispatch.interaction (d : Dispatch R A) (m : Protection R) (conforms : R → Role → Prop) :
    InterpretingInteraction R Role A String Effect where
  inScope := m.inScope
  integrates _ l r := l = .guard ∧ r = .handler
  independentlyCorrect := conforms
  produces r _ _ := d.produced r
  correct r _ _ := d.correct r
  interprets r who method effect := method = "GET" ∧
    match who with
    | .guard => effect = .readOnly ∧ m.certifiesReadOnly r method .verb
    | .handler => d.observedEffect r = some effect
  actsOnPerception r _ _ method perceived actual action :=
    method = "GET" ∧ perceived = .readOnly ∧ d.observedEffect r = some actual ∧ d.becauseOfMethod r action

theorem to_436 {m : Protection R} (d : Dispatch R A) {r a}
    (conforms : R → Role → Prop) (bad : TrustingHTTPPermissionMethods m) (scope : m.inScope r)
    (changed : d.observedEffect r = some .changes) (produced : d.produced r a)
    (used : d.becauseOfMethod r a) (wrong : ¬ d.correct r a) :
    InterpretationConflict (d.interaction m conforms) r :=
  ⟨scope, .guard, .handler, "GET", .readOnly, .changes, a, by decide, ⟨rfl,rfl⟩,
    ⟨rfl,rfl,bad.2 r scope⟩, ⟨rfl,changed⟩, by decide, produced, ⟨rfl,rfl,changed,used⟩, wrong⟩

end CWE.HTTPMethod
