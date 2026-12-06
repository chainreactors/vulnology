import Vulnology.Theories.Material
import Vulnology.CWE.MachineDependentRepresentation
import Vulnology.CWE.PlatformDependentComponent
import Vulnology.CWE.PlatformMeasurement

namespace CWE.PlatformLayout

/-- The contracted functionality may expose the exact size or just whether
the record fits a specified capacity. Both observations use the executed size. -/
inductive Observation where | byteCount | fits (capacity : Nat)
  deriving Lean.FromJson

def Observation.read : Observation → Nat → Nat
  | .byteCount, bytes => bytes
  | .fits capacity, bytes => if bytes ≤ capacity then 1 else 0

structure Contract where
  scope : Scope
  thirdParty : Bool
  observe : Observation
  deriving Lean.FromJson

def Contract.functionality (c : Contract) (s : Sizes) :=
  measured c.scope (c.observe.read s.result32) (c.observe.read s.result64)

inductive Rule where | representation | component

def Rule.Policy : Rule → Type
  | .representation => Unit
  | .component => Contract

structure Evidence (q : Rule) where
  sizes : Sizes
  policy : q.Policy

def Rule.meaning : (q : Rule) → Evidence q → Prop
  | .representation, e => RelianceOnMachineDependentDataRepresentation True (fun _ => True) e.sizes.layout
  | .component, e => UseOfPlatformDependentThirdPartyComponent (e.policy.functionality e.sizes) True
      (e.policy.thirdParty = true)

def Rule.test : (q : Rule) → Evidence q → Bool
  | .representation, e => e.sizes.element32 != e.sizes.element64
  | .component, e => e.policy.thirdParty && e.policy.scope == .both &&
      e.policy.observe.read e.sizes.result32 != e.policy.observe.read e.sizes.result64

theorem Rule.correct (q : Rule) (e : Evidence q) : q.test e = true ↔ q.meaning e := by
  cases q <;> simp [test, meaning, Sizes.layout, Contract.functionality,
    RelianceOnMachineDependentDataRepresentation, UseOfPlatformDependentThirdPartyComponent, varies_iff, and_assoc]

end CWE.PlatformLayout
