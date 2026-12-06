import Vulnology.CWE.LowerLevelLayout
import Vulnology.CWE.InteractionWeaknesses

namespace CWE.LayoutUse

/-- Correct integration requires the layout assumption of the operation
producing this behavior to hold on its representation. -/
theorem integration {u : LayoutUse L} {m : ComponentInteraction C E B} {c left right b}
    (bad : RelianceOnDataMemoryLayout u) (scope : m.inScope c)
    (distinct : left ≠ right) (together : m.integrates c left right)
    (lc : m.independentlyCorrect c left) (rc : m.independentlyCorrect c right)
    (produces : u.reliesOn → m.produces c left right b)
    (spec : m.correct c left right b → u.assumes u.actual) : ImproperInteraction m c :=
  ⟨scope,left,right,b,distinct,together,lc,rc,produces bad.1,fun correct => bad.2 (spec correct)⟩

end CWE.LayoutUse
