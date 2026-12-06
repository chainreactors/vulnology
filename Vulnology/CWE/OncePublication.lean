import Vulnology.CWE.DoubleCheckedLocking

namespace CWE.OncePublication

/-- Projection of a single write-once slot. History tracks completed builds;
returned is the most recent completed access. The value includes the full
immutable record, and may carry its allocation identity. -/
structure State (Value : Type) where
  slot : Option Value
  builds : List Value
  returned : Option Value

inductive Event (Value : Type) where
  | wait | fast (v : Value) | locked (v : Value) | install (v : Value) | created (v : Value)

inductive Step : State V → Event V → State V → Prop where
  | wait (s) : Step s .wait s
  | fast (s : State V) (v : V) (load : s.slot = some v) :
      Step s (.fast v) { s with returned := some v }
  | locked (s : State V) (v : V) (load : s.slot = some v) :
      Step s (.locked v) { s with returned := some v }
  | created (s : State V) (v : V) (published : s.slot = some v) :
      Step s (.created v) { s with returned := some v }
  | install (s : State V) (v : V) (empty : s.slot = none) :
      Step s (.install v) ⟨some v, v :: s.builds, s.returned⟩

def initial : State V := ⟨none, [], none⟩

def State.coherent (s : State V) : Prop :=
  s.builds = s.slot.toList ∧ (s.returned = none ∨ s.returned = s.slot)

theorem preserves (s : State V) (e : Event V) (t : State V) (step : Step s e t)
    (safe : s.coherent) : t.coherent := by
  cases step with
  | wait => exact safe
  | fast _ load => exact ⟨safe.1, Or.inr load.symm⟩
  | locked _ load => exact ⟨safe.1, Or.inr load.symm⟩
  | created _ published => exact ⟨safe.1, Or.inr published.symm⟩
  | install _ empty =>
    have noBuild : s.builds = [] := by simpa [empty] using safe.1
    have noReturn : s.returned = none := safe.2.elim id (fun h => h.trans empty)
    exact ⟨by simp [noBuild], Or.inl noReturn⟩

/-- The unit actor projects any caller; its observed result is the value which
was published. This use has no exclusivity requirement for an immutable read. -/
def protocol (V : Type) : SynchronizationProtocol (State V) (Event V) Unit Unit where
  step := Step
  inScope _ := True
  shared _ := True
  requiresExclusive _ := False
  requiresCoordination _ := True
  overlaps _ _ _ _ := False
  used s _ _ := s.returned.isSome = true
  attempted _ _ _ := True
  coordinated s _ := s.coherent

theorem all_schedules (V : Type) : (protocol V).AllSchedulesCoordinated initial () :=
  fun _ _ run => TransitionSystem.invariant preserves ⟨rfl, Or.inl rfl⟩ run

/-- Reuse the invariant for concrete schedules whose steps have the reviewed
publication projection. Wait includes steps leaving the projection unchanged. -/
theorem coherent_projection {C V : Type} {move : C → Event V → C → Prop}
    (view : C → State V) (refines : ∀ s e t, move s e t → Step (view s) e (view t))
    {start finish events} (fresh : view start = initial) (run : TransitionSystem.Runs move start events finish) :
    (view finish).coherent := by
  have projected := TransitionSystem.simulation view refines run
  rw [fresh] at projected
  exact all_schedules V events _ projected

theorem excludes (V : Type) : ¬ DoubleCheckedLocking (InitializationPlan.doubleCheck () ())
    (protocol V) initial () :=
  InitializationPlan.coordination_excludes _ _ _ _ (all_schedules V)

end CWE.OncePublication
