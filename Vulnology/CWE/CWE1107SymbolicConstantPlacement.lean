import Vulnology.CWE.LiteralConstants

namespace CWE

/-- A resolved use and, when it refers to a symbolic constant, that constant's
definition. A symbol identifies a declaration, independently of its spelling. -/
structure ConstantPlacement (Site Value Symbol Location : Type) where
  use : LiteralConstants.Use Site Value Symbol
  definition : Option (Symbol × Location)

def InsufficientIsolationOfSymbolicConstantDefinitions (p : ConstantPlacement Site Value Symbol Location)
    (centralized isolated : Location → Bool) : Prop :=
  match p.definition with
  | none => False
  | some (symbol, atSite) =>
    p.use.form = .symbolic symbol ∧ centralized atSite = false ∧ isolated atSite = false

instance [DecidableEq Symbol] (p : ConstantPlacement Site Value Symbol Location)
    (centralized isolated : Location → Bool) :
    Decidable (InsufficientIsolationOfSymbolicConstantDefinitions p centralized isolated) := by
  unfold InsufficientIsolationOfSymbolicConstantDefinitions
  split <;> infer_instance

theorem ConstantPlacement.misplaced_iff (p : ConstantPlacement Site Value Symbol Location)
    (centralized isolated : Location → Bool) :
    InsufficientIsolationOfSymbolicConstantDefinitions p centralized isolated ↔
      ∃ symbol loc, p.definition = some (symbol, loc) ∧ p.use.form = .symbolic symbol ∧
        centralized loc = false ∧ isolated loc = false := by
  cases h : p.definition with
  | none => simp [InsufficientIsolationOfSymbolicConstantDefinitions, h]
  | some pair =>
    rcases pair with ⟨symbol, loc⟩
    simp [InsufficientIsolationOfSymbolicConstantDefinitions, h, and_assoc]

end CWE
