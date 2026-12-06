import Vulnology.CWE.EncapsulationBoundary

namespace CWE

/-- Clients are the rest of the code relative to the selected operation.
A route can be a direct call, an indirect dependency or another access path.
A permitted route need not expose the implementation or authorize a different route. -/
structure MachineFunctionIsolation (Operation Data Method Client Route : Type) where
  used : Operation → Prop
  machineDependent : Operation → Prop
  details : Operation → Encapsulation.Boundary Data Method Client
  forbidden : Operation → Client → Route → Prop
  reaches : Operation → Client → Route → Prop

variable {F D M C R : Type}

def MachineFunctionIsolation.breached (m : MachineFunctionIsolation F D M C R) (f : F) : Prop :=
  InsufficientEncapsulation (m.details f) ∨ ∃ c r, m.forbidden f c r ∧ m.reaches f c r

def InsufficientEncapsulationOfMachineDependentFunctionality (m : MachineFunctionIsolation F D M C R) : Prop :=
  ∃ f, m.used f ∧ m.machineDependent f ∧ m.breached f

theorem machine_isolation_iff (m : MachineFunctionIsolation F D M C R) :
    ¬ InsufficientEncapsulationOfMachineDependentFunctionality m ↔
      ∀ f, m.used f → m.machineDependent f → ¬ m.breached f := by
  constructor
  · intro isolated f used dependent breach
    exact isolated ⟨f, used, dependent, breach⟩
  · rintro isolated ⟨f, used, dependent, breach⟩
    exact isolated f used dependent breach

/-- The same client reaches the approved path and is forbidden a second
path. An untraversed forbidden path does not witness a boundary crossing. -/
theorem distinct_routes_boundary :
    ∃ m : MachineFunctionIsolation Unit Empty Empty Unit Bool,
      m.used () ∧ m.machineDependent () ∧ m.reaches () () false ∧ m.forbidden () () true ∧
      ¬ InsufficientEncapsulationOfMachineDependentFunctionality m := by
  let m : MachineFunctionIsolation Unit Empty Empty Unit Bool :=
    ⟨fun _ => True, fun _ => True, fun _ => ⟨fun _ _ => False, fun _ _ => False⟩,
     fun _ _ r => r = true, fun _ _ r => r = false⟩
  refine ⟨m, trivial, trivial, rfl, rfl, ?_⟩
  rintro ⟨_, _, _, ⟨_, _, hidden, _⟩ | ⟨_, r, forbidden, reached⟩⟩
  · exact hidden
  · exact Bool.noConfusion (forbidden.symm.trans reached)

end CWE
