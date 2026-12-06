import Vulnology.CWE.CWE1284QuantityValidation
import Vulnology.CWE.CWE1285IndexValidation
import Vulnology.CWE.CWE1286SyntaxValidation
import Vulnology.CWE.CWE1287TypeValidation
import Vulnology.CWE.CWE1288ConsistencyValidation
import Vulnology.CWE.CWE1289EquivalenceValidation

/-! Explicit input lists describe policy content. A separate validation site
records the actual decision. Additional guards can compensate for a bad list,
so list defects do not silently supply an accepted or processed input. -/
namespace CWE

universe u v

inductive InputListMode where
  | allow
  | deny
  deriving DecidableEq

structure InputListProtection (Input : Type u) (Key : Type v) where
  validation : InputValidation Input
  project : Input → Key
  entries : List Key
  mode : InputListMode
  reliesOnList : Input → Prop

abbrev InputListProtection.Listed (p : InputListProtection Input Key) (input : Input) : Prop :=
  p.project input ∈ p.entries

abbrev InputListProtection.Applies (p : InputListProtection Input Key) (input : Input) : Prop :=
  p.validation.Applies input ∧ p.reliesOnList input

theorem InputListProtection.acceptedUnsafe_implies_improperInputValidation
    {p : InputListProtection Input Key} {input : Input} (applies : p.Applies input)
    (accepted : p.validation.site.check input = some true) (notSafe : ¬ p.validation.property input) :
    ImproperInputValidation p.validation input :=
  ⟨applies.1, fun correct => notSafe (Decision.accepted_implies_property correct accepted)⟩

end CWE
