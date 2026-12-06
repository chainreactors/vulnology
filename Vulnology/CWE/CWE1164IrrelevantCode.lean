import Vulnology.Theories.CodeRemoval

namespace CWE

/-- CWE-1164: a present code occurrence is not essential to the intended
functionality or correctness: actual removal preserves all approved behavior.
This includes unreachable code, effect-free operations and optimizable unused
initialization only when their complete removal has no relevant effect. -/
def IrrelevantCode {Input Site Observation : Type}
    (m : CodeRemoval Input Site Observation) (site : Site) : Prop :=
  m.occurs site ∧ m.preserves site

theorem CodeRemoval.irrelevant_of_absent_dependency {m : CodeRemoval Input Site Observation}
    {site : Site} {dependency : Prop} (present : m.occurs site)
    (change : ∀ i o, ¬ (m.original i o ↔ m.without site i o) → dependency)
    (absent : ¬ dependency) : IrrelevantCode m site :=
  ⟨present, fun i o => Classical.byContradiction (fun changed => absent (change i o changed))⟩

end CWE
