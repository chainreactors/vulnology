import Vulnology.Mod.SpecialElementFiltering

/-! Location rules carry their actual parameters, rather than a CWE label.
Their effect must match removal/survival of the original required instances. -/
namespace CWE

universe u v w x y

inductive FilterLocations (Input : Type u) where
  | absolute (positions : List Nat)
  | relative (marker : Input → Nat) (offsets : List Int)
  | selected (test : Input → Nat → Bool)

def FilterLocations.Matches (rule : FilterLocations Input) (input : Input) (position : Nat) : Prop :=
  match rule with
  | .absolute positions => position ∈ positions
  | .relative marker offsets => (position : Int) - (marker input : Int) ∈ offsets
  | .selected test => test input position = true

instance (rule : FilterLocations Input) (input : Input) (position : Nat) :
    Decidable (rule.Matches input position) := by
  cases rule <;> unfold FilterLocations.Matches <;> infer_instance

structure LocatedFiltering (Input : Type u) (Wire : Type v) (Meaning : Type w)
    (Occurrence : Type x) (Element : Type y) where
  instances : FilteringInstances Input Wire Meaning Occurrence Element
  position : Input → Occurrence → Nat
  locations : FilterLocations Input

abbrev LocatedFiltering.ObeysLocations
    (f : LocatedFiltering Input Wire Meaning Occurrence Element) (input : Input) (wire : Wire) : Prop :=
  ∀ occurrence element, f.instances.occurs (f.instances.filtering.source input) occurrence element →
    f.instances.mustRemove input element →
      (f.instances.occurs wire occurrence element ↔
        ¬ f.locations.Matches input (f.position input occurrence))

end CWE
