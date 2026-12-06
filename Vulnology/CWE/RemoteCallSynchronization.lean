import Vulnology.CWE.RemoteCallTimeout
import Vulnology.CWE.SynchronizationModel

namespace CWE.RemoteAccess

/-- Tie the synchronous call to an actual synchronization attempt on that
resource and a feasible schedule violating its coordination requirement. -/
theorem to_synchronization {I R M E A : Type} {m : RemoteAccess I R} {i : I}
    {p : SynchronizationProtocol M E R A} {initial : M}
    (shared : ∀ r, m.calls i r → m.remote i r → p.inScope r ∧ p.shared r ∧ p.requiresCoordination r)
    (attempt : ∀ r, m.calls i r → m.synchronous i → ∃ trace final actor,
      TransitionSystem.Runs p.step initial trace final ∧ p.used final r actor ∧ p.attempted final r actor)
    (uncoordinated : ∀ r limit, m.calls i r → m.effective i r limit → limit.unbounded →
      ¬ p.AllSchedulesCoordinated initial r)
    (h : SynchronousAccessWithoutTimeout m i) : IncorrectSynchronization p initial := by
  obtain ⟨r,t,ran,sync,remote,used,unbounded⟩ := h
  obtain ⟨scope,share,required⟩ := shared r ran remote
  obtain ⟨trace,final,actor,steps,access,started⟩ := attempt r ran sync
  exact ⟨trace,final,steps,r,actor,scope,share,required,access,started,uncoordinated r t ran used unbounded⟩

/-- A remote service can be private to its only caller. -/
theorem private_remote {M E A : Type} (p : SynchronizationProtocol M E Unit A) (initial : M) (privateUse : ¬ p.shared ()) :
    SynchronousAccessWithoutTimeout (RemoteAccess.observed True True .absent) () ∧
      ¬ IncorrectSynchronization p initial := by
  refine ⟨(RemoteAccess.observed_iff ..).2 ⟨trivial,trivial,trivial⟩, ?_⟩
  rintro ⟨_,_,_,_,_,_,shared,_⟩
  exact privateUse shared

end CWE.RemoteAccess
