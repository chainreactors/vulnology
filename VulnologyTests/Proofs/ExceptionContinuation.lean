import Vulnology.CWE.ExceptionContinuation

namespace VulnologyTests.Proofs.ExceptionContinuation

theorem case_248_to_705_observed_continuation_requires_local_catch : (
open CWE in ∀ {C E L : Type} (m : ExceptionDispatch C E)
  (next : C → E → Option (Option L)) (permitted : C → E → Option L → Prop) c,
  UncaughtException m c →
  (∀ e, m.thrown c = some e → ¬ m.caught c e → ∃ d, next c e = some d) →
  (∀ e d, m.thrown c = some e → next c e = some d → permitted c e d → m.caught c e) →
  IncorrectControlFlowScoping (m.continuation next permitted) c
) :=
open CWE in fun _ _ _ _ uncaught recorded requiresCatch => ExceptionDispatch.uncaught_implies_incorrectContinuation uncaught recorded requiresCatch

end VulnologyTests.Proofs.ExceptionContinuation
