import Vulnology.Theories.SpecifiedBehavior

namespace CWE.ValidationFramework

inductive Provider where
  | language | framework | library
  deriving DecidableEq

/-- An occurrence includes the input, deployment and validation boundary.
A use can include configuration, operands and handling of the result.
An observed omission is distinct from the absence of a trace. -/
structure Model (Occurrence Framework Use : Type) where
  received : Occurrence → Prop
  provided : Occurrence → Provider → Framework → Prop
  applicable : Occurrence → Framework → Prop
  observed : Occurrence → Framework → Option Use → Prop
  proper : Occurrence → Framework → Use → Prop

def Model.behavior (m : Model I F U) : SpecifiedBehavior.Model I F Provider (Option U) where
  inScope := m.received
  specified i f provider := m.provided i provider f ∧ m.applicable i f
  performs i f _ := m.observed i f
  conforms i f _ actual := ∃ call, actual = some call ∧ m.proper i f call

end CWE.ValidationFramework

namespace CWE

def ImproperUseOfValidationFramework (m : ValidationFramework.Model I F U) (i : I) : Prop :=
  SpecifiedBehavior.Violation m.behavior i

namespace ValidationFramework

theorem observed_omission {m : Model I F U} {i f provider}
    (received : m.received i) (provided : m.provided i provider f) (applies : m.applicable i f)
    (skipped : m.observed i f none) : ImproperUseOfValidationFramework m i :=
  ⟨received, f, provider, none, ⟨provided, applies⟩, skipped, fun ⟨_, impossible, _⟩ => Option.noConfusion impossible⟩

theorem absent_provider {m : Model I F U} {i : I}
    (absent : ∀ f provider, ¬ m.provided i provider f) : ¬ ImproperUseOfValidationFramework m i := by
  rintro ⟨_, f, provider, _, ⟨provided, _⟩, _⟩
  exact absent f provider provided

theorem no_observation {m : Model I F U} {i : I} (unknown : ∀ f actual, ¬ m.observed i f actual) :
    ¬ ImproperUseOfValidationFramework m i :=
  SpecifiedBehavior.absent_performances_exclude_attribution (fun f _ actual => unknown f actual)

/-- With the provider and applicability established, a single observed call
or omission has exactly one source of attribution in this projection. -/
def one (applicable : Bool) (actual : Option U) (proper : U → Prop) : Model Unit Unit U where
  received _ := True
  provided _ provider _ := provider = .library
  applicable _ _ := applicable = true
  observed _ _ outcome := outcome = actual
  proper _ _ := proper

theorem one_iff (applicable : Bool) (actual : Option U) (proper : U → Prop) :
    ImproperUseOfValidationFramework (one applicable actual proper) () ↔
      applicable = true ∧ ¬ ∃ call, actual = some call ∧ proper call := by
  constructor
  · rintro ⟨_, _, _, result, ⟨_, req⟩, seen, wrong⟩
    change result = actual at seen
    subst result
    exact ⟨req, wrong⟩
  · rintro ⟨req, wrong⟩
    exact ⟨trivial, (), .library, actual, ⟨rfl, req⟩, rfl, wrong⟩

end ValidationFramework
end CWE
