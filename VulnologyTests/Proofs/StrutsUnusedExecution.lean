import Vulnology.CWE.StrutsUnusedExecution

namespace VulnologyTests.Proofs.StrutsUnusedExecution

theorem case_107_to_561 : (
open CWE CWE.Struts in ∀ {S K F : Type} {v : Form S K F} {uses : S → Prop} {State Event : Type} {m : CodeExecution State Event S} (bad : StrutsUnusedValidationForm v uses) (present : m.occurs v.site) (dispatch : ∀ entry state trace, m.entry entry → TransitionSystem.Runs m.step entry trace state → m.atSite state v.site → uses v.site), DeadCode m v.site
) :=
fun {S K F v uses State Event m} bad present dispatch => CWE.Struts.unused_to_dead (v := v) (uses := uses) (m := m) bad present dispatch

end VulnologyTests.Proofs.StrutsUnusedExecution
