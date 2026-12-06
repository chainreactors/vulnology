import Vulnology.CWE.RegularExpressionMatching
import Vulnology.CWE.NeutralizationModel

namespace CWE.ExecutableRegex

structure Application (Occurrence Pattern Subject Component Value : Type) where
  matching : RegularExpressionMatching Occurrence Pattern Subject
  userControls : Occurrence → Value → Prop
  executablePart : Occurrence → Pattern → Component → Prop
  receives : Occurrence → Component → Value → Prop
  insertModifier : Occurrence → Pattern → Value → Pattern → Prop
  executionEnabled : Occurrence → Pattern → Prop

variable {O P S C V : Type}

/-- An inserted modifier is feasible at this call, with all other input held
fixed. The observed pattern may be the original or the resulting pattern. -/
def Application.enables (m : Application O P S C V) (o : O) (effective : P) (v : V) :=
  ∃ original, (m.matching.expression o = original ∨ m.matching.expression o = effective) ∧
    m.insertModifier o original v effective ∧ ¬ m.executionEnabled o original ∧ m.executionEnabled o effective

def Application.cause (m : Application O P S C V) (o : O) (p : P) (v : V) :=
  m.userControls o v ∧
    ((p = m.matching.expression o ∧ ∃ part, m.executablePart o p part ∧ m.receives o part v) ∨
      m.enables o p v)

end CWE.ExecutableRegex

namespace CWE

def ExecutableRegularExpressionError (m : ExecutableRegex.Application O P S C V) (o : O) :=
  (∃ result, m.matching.Performed o result) ∧ ∃ p v, m.cause o p v

namespace ExecutableRegex
variable {O P S C V M : Type}

theorem fixed_data_pattern {m : Application O P S C V} {o}
    (data : ∀ part, ¬ m.executablePart o (m.matching.expression o) part)
    (fixed : ∀ original v changed, ¬ m.insertModifier o original v changed) :
    ¬ ExecutableRegularExpressionError m o := by
  rintro ⟨_, p, v, _, (⟨rfl, part, executable, _⟩ | ⟨original, _, inserted, _⟩)⟩
  · exact data part executable
  · exact fixed original v p inserted

theorem to_77 {m : Application O P S C V} {c : CommandFlow O P M} {o}
    (bad : ExecutableRegularExpressionError m o)
    (scope : c.elements.flow.inScope o) (received : c.elements.received o)
    (external : c.elements.externallyInfluenced o) (constructed : c.elements.constructed o)
    (command : ∀ p v, m.cause o p v → ∃ result, SpecialElementChange c.elements o p result ∧
      c.interpretCommand (c.language o) p result) : CommandInjection c o := by
  obtain ⟨_, p, v, cause⟩ := bad
  obtain ⟨result, changed, interpreted⟩ := command p v cause
  exact ⟨scope, received, external, constructed, p, result, changed, interpreted⟩

end ExecutableRegex
end CWE
