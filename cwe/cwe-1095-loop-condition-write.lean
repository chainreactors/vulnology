namespace CWE.LoopConditionWrite

structure Access (Site Binding : Type) where
  site : Site
  binding : Binding

/-- The condition dependencies and writes are for one loop. Body writes are
restricted to the agreed execution or reachability scope. -/
structure Loop (Site Binding : Type) where
  site : Site
  reads : List (Access Site Binding)
  writes : List (Access Site Binding)

def Loop.updatesCondition {Site Binding : Type} (loop : Loop Site Binding) : Prop :=
  ∃ read ∈ loop.reads, ∃ write ∈ loop.writes, read.binding = write.binding

instance {Site Binding : Type} [DecidableEq Binding] (loop : Loop Site Binding) :
    Decidable loop.updatesCondition := by
  unfold Loop.updatesCondition
  infer_instance

end CWE.LoopConditionWrite

namespace CWE

/-- A write in a loop body targets the same resolved storage that its
control condition depends on. Assignment to a shadowing declaration does
not count, and no subsequent iteration is required. -/
def LoopConditionValueUpdated {Site Binding : Type} (loops : List (LoopConditionWrite.Loop Site Binding)) : Prop :=
  ∃ loop ∈ loops, loop.updatesCondition

instance {Site Binding : Type} [DecidableEq Binding] (loops : List (LoopConditionWrite.Loop Site Binding)) :
    Decidable (LoopConditionValueUpdated loops) := by
  unfold LoopConditionValueUpdated
  infer_instance

end CWE

namespace CWE.LoopConditionWrite

theorem updates_iff_excess {S B : Type} [DecidableEq B] (loops : List (Loop S B)) :
    LoopConditionValueUpdated loops ↔ 0 < (loops.filter (fun loop => decide loop.updatesCondition)).length := by
  simp [LoopConditionValueUpdated, List.length_pos_iff_exists_mem, List.mem_filter]

end CWE.LoopConditionWrite
