import Vulnology.Theories.Material

/-! Shared source identities for control-flow and binding evidence. These
records carry observations; domain predicates are defined by each consumer. -/
namespace CWE.SourceFlow

structure Access where
  site : Nat
  binding : Nat
  deriving Lean.FromJson, DecidableEq

structure Edge where
  origin : Nat
  destination : Nat
  deriving Lean.FromJson, DecidableEq

structure Statement where
  site : Nat
  reads : List Access
  writes : List Access
  deriving Lean.FromJson, DecidableEq

def Statement.within (row : Statement) (start stop size : Nat) : Prop :=
  start ≤ row.site ∧ row.site < stop ∧ (row.writes.map Access.binding).Nodup ∧
    (∀ access ∈ row.reads ++ row.writes, row.site ≤ access.site ∧ access.site < stop ∧ access.binding < size)

instance (row : Statement) (start stop size : Nat) : Decidable (row.within start stop size) := by
  unfold Statement.within
  infer_instance


end CWE.SourceFlow
