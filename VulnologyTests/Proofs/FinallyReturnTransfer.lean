import Vulnology.CWE.FinallyReturnTransfer

namespace VulnologyTests.Proofs.FinallyReturnTransfer

theorem case_584_finalizer_transfer : (
∀ {B S L T C : Type} (r : CWE.ControlResume.FinalizerRoute B S L) (task : T) (cause : CWE.ControlResume.Trigger C) (permitted : Option L → Prop), permitted r.pending → CWE.ReturnInsideFinally r.syntaxScope ∧ (CWE.IncorrectControlFlowScoping (r.observation task cause permitted).model () ↔ r.taken = true ∧ ¬ permitted r.redirected)
) :=
@CWE.ControlResume.finalizer_transfer_iff

theorem case_584_untaken_boundary : (
∀ {B S L T C : Type} (r : CWE.ControlResume.FinalizerRoute B S L) (task : T) (cause : CWE.ControlResume.Trigger C) (permitted : Option L → Prop), permitted r.pending → r.taken = false → CWE.ReturnInsideFinally r.syntaxScope ∧ ¬ CWE.IncorrectControlFlowScoping (r.observation task cause permitted).model ()
) :=
@CWE.ControlResume.untaken_finalizer_boundary

end VulnologyTests.Proofs.FinallyReturnTransfer
