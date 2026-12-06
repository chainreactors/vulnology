import Vulnology.Theories.Material
import Vulnology.CWE.SystemFunctionIsolation
import Vulnology.CWE.MachineFunctionIsolation
import Vulnology.CWE.PlatformMeasurement

namespace CWE.ArchivedLayout

open PlatformLayout (Sizes measured varies_iff)

structure Owners where
  provider : String
  client : String
  deriving DecidableEq, Lean.FromJson

/-- Only the selected C implementation and the product caller belong to the
product. The provider implements sizeof without any external dependency. -/
def placement (o : Owners) (s : Sizes) : SystemFunctionPlacement Unit String where
  inProduct _ := True
  systemDependent _ := (measured .both s.result32 s.result64).varies
  owner _ := o.provider
  standalone m := m = o.provider ∧ m ≠ o.client

/-- The policy covers the direct call and what the consumer can distinguish
about the target ABI through the unmodified returned byte count. -/
structure Interface where
  hideABI : Bool
  forbidDirect : Bool
  deriving Lean.FromJson

def Interface.details (i : Interface) (s : Sizes) : Encapsulation.Boundary Unit Empty Unit where
  mustHide d _ := d = .representation () ∧ i.hideABI = true
  exposed d _ := d = .representation () ∧ (measured .both s.result32 s.result64).varies

def Interface.model (i : Interface) (s : Sizes) : MachineFunctionIsolation Unit Unit Empty Unit Unit where
  used _ := True
  machineDependent _ := (measured .both s.result32 s.result64).varies
  details _ := i.details s
  forbidden _ _ _ := i.forbidDirect = true
  reaches _ _ _ := True

theorem distinguishable_iff (i : Interface) (s : Sizes) : InsufficientEncapsulation (i.details s) ↔
    i.hideABI = true ∧ s.result32 ≠ s.result64 := by
  constructor
  · rintro ⟨_, _, ⟨_, hide⟩, _, varies⟩
    exact ⟨hide, (varies_iff _ _ _).mp varies |>.2⟩
  · rintro ⟨hide, different⟩
    exact ⟨.representation (), (), ⟨rfl, hide⟩, rfl, (varies_iff _ _ _).mpr ⟨rfl, different⟩⟩

inductive Rule where | placement | interface

def Rule.Policy : Rule → Type
  | .placement => Unit
  | .interface => Interface

structure Evidence (q : Rule) where
  sizes : Sizes
  owners : Owners
  policy : q.Policy

def Rule.meaning : (q : Rule) → Evidence q → Prop
  | .placement, e => InsufficientIsolationOfSystemDependentFunctions (ArchivedLayout.placement e.owners e.sizes)
  | .interface, e => InsufficientEncapsulationOfMachineDependentFunctionality (e.policy.model e.sizes)

def Rule.test : (q : Rule) → Evidence q → Bool
  | .placement, e => e.sizes.result32 != e.sizes.result64 && e.owners.provider == e.owners.client
  | .interface, e => e.sizes.result32 != e.sizes.result64 && (e.policy.hideABI || e.policy.forbidDirect)

theorem Rule.correct (q : Rule) (e : Evidence q) : q.test e = true ↔ q.meaning e := by
  cases q with
  | placement => simp [test, meaning, ArchivedLayout.placement, InsufficientIsolationOfSystemDependentFunctions, varies_iff]
  | interface =>
    simp only [test, Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true, meaning,
      InsufficientEncapsulationOfMachineDependentFunctionality, MachineFunctionIsolation.breached, Interface.model,
      distinguishable_iff, varies_iff]
    simp
    intro different
    simp [different]

end CWE.ArchivedLayout
