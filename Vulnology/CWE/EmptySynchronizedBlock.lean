import Vulnology.CWE.CWE1071EmptyCodeBlock

namespace CWE

/-- The monitor is attached to the synchronized statement itself. A synchronized
method modifier and a plain braced block do not produce this region. -/
structure MonitorBlock (Callable Site : Type) extends CallableCodeBlock Callable Site where
  monitor : Site

def EmptySynchronizedBlock {Callable Site : Type} (owner : Callable) (blocks : List (MonitorBlock Callable Site)) : Prop :=
  CallableCodeBlock.emptyIn owner (blocks.map MonitorBlock.toCallableCodeBlock)

instance {Callable Site : Type} [DecidableEq Callable] (owner : Callable) (blocks : List (MonitorBlock Callable Site)) :
    Decidable (EmptySynchronizedBlock owner blocks) := inferInstanceAs (Decidable (CallableCodeBlock.emptyIn _ _))

namespace MonitorBlock

theorem same_empty_site {Callable Site : Type} {owner : Callable} {blocks : List (MonitorBlock Callable Site)}
    (bad : EmptySynchronizedBlock owner blocks) :
    ∃ b ∈ blocks, b.callable = owner ∧ EmptyCodeBlock b.containsCode := by
  obtain ⟨_,member,scope,empty⟩ := bad
  obtain ⟨b,here,rfl⟩ := List.mem_map.mp member
  exact ⟨b,here,scope,empty⟩

end MonitorBlock
end CWE
