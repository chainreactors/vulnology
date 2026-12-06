import Vulnology.CWE.ServletException

namespace VulnologyTests.Proofs.ServletException

theorem case_600_to_248 : (
open CWE CWE.ServletException in ∀ {C E : Type} {d : ExceptionDispatch C E} {servlet : C → Prop} {c}, UncaughtExceptionInServlet d servlet c → UncaughtException d c
) :=
fun h => CWE.ServletException.to_uncaught h

theorem case_600_all_in_scope : (
open CWE CWE.ServletException in ∀ {C E : Type} (d : ExceptionDispatch C E) (servlet : C → Prop), (∀ c, servlet c → d.inScope c → ∀ e, d.thrown c = some e → d.caught c e) ↔ ¬ ∃ c, UncaughtExceptionInServlet d servlet c
) :=
fun d servlet => CWE.ServletException.coverage_iff d servlet

theorem case_600_outside_servlet : (
open CWE CWE.ServletException in ∀ msg, let e : Exit := ⟨false,some msg⟩; UncaughtException e.dispatch () ∧ ¬ e.violation
) :=
CWE.ServletException.thread_exit

theorem case_600_actual_exit : (
open CWE CWE.ServletException in ∀ e : Exit, e.violation ↔ e.servlet = true ∧ e.outgoing.isSome = true
) :=
CWE.ServletException.Exit.violation_iff

end VulnologyTests.Proofs.ServletException
