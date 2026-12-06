namespace CWE.ControlScripting

/-- A component-category designation can be class-wide. An IObjectSafety report
belongs to one specific interface on the same control. -/
inductive Target (I : Type) where
  | component | interface (value : I)
  deriving DecidableEq

structure Designations (R C I : Type) where
  included : R → C → Prop
  activeX : R → C → Prop
  restricted : R → C → Prop
  applies : R → C → Target I → Prop
  markedSafeForScripting : R → C → Target I → Prop

end CWE.ControlScripting

namespace CWE
variable {R C I : Type}

def UnsafeActiveXControlMarkedSafeForScripting (m : ControlScripting.Designations R C I) (r : R) (c : C) : Prop :=
  m.included r c ∧ m.activeX r c ∧ m.restricted r c ∧
    ∃ target, m.applies r c target ∧ m.markedSafeForScripting r c target

namespace ControlScripting

structure Assessment where
  included : Bool
  control : Bool
  restricted : Bool
  target : Target String
  designation : Option (Target String)

def Assessment.model (a : Assessment) : Designations Unit Unit String where
  included _ _ := a.included = true
  activeX _ _ := a.control = true
  restricted _ _ := a.restricted = true
  applies _ _ t := t = a.target
  markedSafeForScripting _ _ t := a.designation = some t

theorem Assessment.finding_iff (a : Assessment) : UnsafeActiveXControlMarkedSafeForScripting a.model () () ↔
    a.included = true ∧ a.control = true ∧ a.restricted = true ∧ a.designation = some a.target := by
  simp [UnsafeActiveXControlMarkedSafeForScripting,Assessment.model]

instance (a : Assessment) : Decidable (UnsafeActiveXControlMarkedSafeForScripting a.model () ()) :=
  decidable_of_iff _ a.finding_iff.symm

def marked : Assessment := ⟨true,true,true,.component,some .component⟩

end ControlScripting
end CWE
