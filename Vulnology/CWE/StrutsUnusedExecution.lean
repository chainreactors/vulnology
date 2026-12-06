import Vulnology.CWE.StrutsFormUse
import Vulnology.CWE.CWE561DeadCode

namespace CWE.Struts

theorem unused_to_dead {State Event S K F : Type} {v : Form S K F} {uses : S → Prop} {m : CodeExecution State Event S}
    (unused : StrutsUnusedValidationForm v uses) (present : m.occurs v.site)
    (dispatch : ∀ entry state trace, m.entry entry → TransitionSystem.Runs m.step entry trace state →
      m.atSite state v.site → uses v.site) : DeadCode m v.site :=
  ⟨present,fun ⟨entry,state,trace,start,ran,atSite⟩ => unused (dispatch entry state trace start ran atSite)⟩

end CWE.Struts
