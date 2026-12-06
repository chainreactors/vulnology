namespace CWE

/-- An input fixes the invocation context. Work can range over feasible runs
and finite prefixes of an unfinished run. Size and work use the units in the
same reviewed performance requirement. -/
structure AlgorithmWork (Input : Type) where
  size : Input → Nat
  incurred : Input → Nat → Prop

structure GrowthRequirement where
  permits : (Nat → Nat) → Prop
  available : ∃ bound, permits bound

/-- All affine bounds are permitted for a fixed algorithm and deployment.
The coefficients cannot be chosen anew for each individual input. -/
def GrowthRequirement.linear : GrowthRequirement where
  permits bound := ∃ a b : Nat, bound = fun n => a*n+b
  available := ⟨_,1,0,rfl⟩

def AlgorithmWork.overruns (m : AlgorithmWork I) (p : GrowthRequirement)
    (eligible : I → Nat → Prop) : Prop :=
  ∀ bound, p.permits bound → ∃ i w, m.incurred i w ∧ eligible i w ∧ bound (m.size i) < w

theorem AlgorithmWork.overrun_has_execution {m : AlgorithmWork I} {p : GrowthRequirement}
    {eligible : I → Nat → Prop} (over : m.overruns p eligible) :
    ∃ i w, m.incurred i w ∧ eligible i w := by
  obtain ⟨bound,allowed⟩ := p.available
  obtain ⟨i,w,ran,relevant,_⟩ := over bound allowed
  exact ⟨i,w,ran,relevant⟩

structure PerformanceExposure (Input : Type) where
  /-- Executions of the assessed high-cost behavior, identified by the host.
  Both the growth proof and the reachable performance impact refer to it. -/
  costlyBehavior : Input → Nat → Prop
  inducible : Input → Nat → Prop
  canImpair : Input → Nat → Prop

def PerformanceExposure.trigger (e : PerformanceExposure I) (m : AlgorithmWork I) : Prop :=
  ∃ i w, m.incurred i w ∧ e.costlyBehavior i w ∧ e.inducible i w ∧ e.canImpair i w

def InefficientAlgorithmicComplexity (m : AlgorithmWork I) (p : GrowthRequirement)
    (exposure : PerformanceExposure I) : Prop :=
  m.overruns p exposure.costlyBehavior ∧ exposure.trigger m

theorem AlgorithmWork.bounded {m : AlgorithmWork I} {p : GrowthRequirement} {bound : Nat → Nat}
    (permitted : p.permits bound) {eligible : I → Nat → Prop}
    (within : ∀ i w, m.incurred i w → eligible i w → w ≤ bound (m.size i)) :
    ¬ m.overruns p eligible := by
  intro insufficient
  obtain ⟨i,w,ran,relevant,over⟩ := insufficient bound permitted
  exact (Nat.not_lt_of_ge (within i w ran relevant)) over

theorem AlgorithmWork.no_exposure {m : AlgorithmWork I} {p : GrowthRequirement} {e : PerformanceExposure I}
    (isolated : ∀ i w, m.incurred i w → e.inducible i w → ¬ e.canImpair i w) :
    ¬ InefficientAlgorithmicComplexity m p e := by
  rintro ⟨_, i,w,ran,_,induced,harm⟩
  exact isolated i w ran induced harm

theorem AlgorithmWork.growth_mono {m : AlgorithmWork I} {p : GrowthRequirement}
    {selected included : I → Nat → Prop} (covers : ∀ i w, m.incurred i w → selected i w → included i w)
    (over : m.overruns p selected) : m.overruns p included := by
  intro bound allowed
  obtain ⟨i,w,ran,member,excess⟩ := over bound allowed
  exact ⟨i,w,ran,covers i w ran member,excess⟩

end CWE
