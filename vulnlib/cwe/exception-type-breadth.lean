namespace CWE.ExceptionType

inductive Role where
  | handler | throwsClause | raiseOperand
  deriving DecidableEq

/-- The allowed upper bounds are the independent precision contract for
this site. Subtyping is supplied by the language or the exception protocol. -/
structure Site (T : Type) where
  role : Role
  nominal : T
  bounds : List T

def TooBroad (subtype : T → T → Prop) (s : Site T) : Prop :=
  (∃ b ∈ s.bounds, subtype b s.nominal) ∧ ¬ ∃ b ∈ s.bounds, subtype s.nominal b

instance (subtype : T → T → Prop) [DecidableRel subtype] (s : Site T) :
    Decidable (TooBroad subtype s) := by unfold TooBroad; infer_instance

theorem within_bound_excludes {subtype : T → T → Prop} {s : Site T} {bound}
    (approved : bound ∈ s.bounds) (specific : subtype s.nominal bound) : ¬ TooBroad subtype s :=
  fun broad => broad.2 ⟨bound, approved, specific⟩

end CWE.ExceptionType

namespace CWE

def CatchForGenericException (subtype : T → T → Prop) (s : ExceptionType.Site T) : Prop :=
  s.role = .handler ∧ ExceptionType.TooBroad subtype s

/-- An interface may declare a broad signal or the code may explicitly raise
one. The role retains which assertion is supported at this site. -/
def ThrowsForGenericException (subtype : T → T → Prop) (s : ExceptionType.Site T) : Prop :=
  (s.role = .throwsClause ∨ s.role = .raiseOperand) ∧ ExceptionType.TooBroad subtype s

instance (subtype : T → T → Prop) [DecidableRel subtype] (s : ExceptionType.Site T) :
    Decidable (CatchForGenericException subtype s) := by unfold CatchForGenericException; infer_instance

instance (subtype : T → T → Prop) [DecidableRel subtype] (s : ExceptionType.Site T) :
    Decidable (ThrowsForGenericException subtype s) := by unfold ThrowsForGenericException; infer_instance

theorem catch_and_signal_exclusive {subtype : T → T → Prop} {s : ExceptionType.Site T}
    (caught : CatchForGenericException subtype s) : ¬ ThrowsForGenericException subtype s := by
  rintro ⟨declared | raised, _⟩
  · cases caught.1.symm.trans declared
  · cases caught.1.symm.trans raised

end CWE
