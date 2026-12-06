import Vulnology.CWE.LoginCallContext

namespace VulnologyTests.Proofs.LoginCallContext

theorem case_558_multi : (
open CWE CWE.LoginCall in let e : Observation := ⟨some (.getlogin,3),[3,9]⟩; UseOfGetloginInMultithreadedApplication e.context ()
) :=
by decide

theorem case_558_single : (
open CWE CWE.LoginCall in let e : Observation := ⟨some (.getlogin,3),[3]⟩; ¬ UseOfGetloginInMultithreadedApplication e.context ()
) :=
by decide

theorem case_558_same_thread_twice : (
open CWE CWE.LoginCall in let e : Observation := ⟨some (.getlogin,3),[3,3]⟩; ¬ UseOfGetloginInMultithreadedApplication e.context ()
) :=
by decide

theorem case_558_buffered : (
open CWE CWE.LoginCall in let e : Observation := ⟨some (.getlogin_r,3),[3,9]⟩; ¬ UseOfGetloginInMultithreadedApplication e.context ()
) :=
by decide

theorem case_558_other_call : (
open CWE CWE.LoginCall in let e : Observation := ⟨some (.other,3),[3,9]⟩; ¬ UseOfGetloginInMultithreadedApplication e.context ()
) :=
by decide

theorem case_558_not_entered : (
open CWE CWE.LoginCall in let e : Observation := ⟨none,[3,9]⟩; ¬ UseOfGetloginInMultithreadedApplication e.context ()
) :=
by decide

theorem case_558_caller_not_live : (
open CWE CWE.LoginCall in let e : Observation := ⟨some (.getlogin,3),[7,9]⟩; ¬ UseOfGetloginInMultithreadedApplication e.context ()
) :=
by decide

theorem case_558_to_663 : (
open CWE CWE.LoginCall in ∀ {C T M E F R : Type} {m : Context C T} {c : C} {p : ConcurrentInvocation M E F Operation R} {initial : M} {selected : C → TransitionSystem.History.Move M E → Prop} {owner : F → T}, UseOfGetloginInMultithreadedApplication m c → p.nonReentrantFunction .getlogin → (∀ caller peer, m.entered c = some (.getlogin,caller) → m.live c caller → m.live c peer → peer ≠ caller → Nonempty (Overlap p initial (selected c) owner caller peer)) → ConcurrentNonReentrantCall p initial
) :=
CWE.LoginCall.to_663

theorem case_558_parked_without_competition : (
open CWE CWE.LoginCall in ∀ {M E F R : Type} (p : ConcurrentInvocation M E F Operation R) (i : M), (∀ state original competitor, ¬ p.competing state original competitor) → UseOfGetloginInMultithreadedApplication parked.context () ∧ ¬ ConcurrentNonReentrantCall p i
) :=
CWE.LoginCall.parked_without_competition

end VulnologyTests.Proofs.LoginCallContext
