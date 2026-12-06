import Vulnology.CWE.ThreadEntry
import Vulnology.CWE.SynchronizationModel

namespace CWE.ThreadDispatch

/-- The attempted dispatch must be a use under a coordination contract. Bind
the same invocation to an actual run whose postcondition failed. -/
theorem incorrect_parent {C R S E A : Type} {m : ThreadDispatch C R} {call : C}
    {p : SynchronizationProtocol S E R A} {initial : S}
    (resource : m.needsStart call (m.receiver call) →
      p.inScope (m.receiver call) ∧ p.shared (m.receiver call) ∧ p.requiresCoordination (m.receiver call))
    (effect : m.thread (m.receiver call) → m.called call = .run → ∃ trace final actor,
      TransitionSystem.Runs p.step initial trace final ∧ p.used final (m.receiver call) actor ∧
      p.attempted final (m.receiver call) actor ∧ ¬ p.coordinated final (m.receiver call))
    (bad : CallsThreadRunInsteadOfStart m call) : IncorrectSynchronization p initial := by
  obtain ⟨thread,needed,run⟩ := bad
  obtain ⟨scope,shared,required⟩ := resource needed
  obtain ⟨trace,final,actor,steps,used,attempted,failed⟩ := effect thread run
  exact ⟨trace,final,steps,_,actor,scope,shared,required,used,attempted,fun all => failed (all trace final steps)⟩

theorem private_work {S E A : Type} (p : SynchronizationProtocol S E Unit A) (initial : S)
    (privateWork : ¬ p.shared ()) :
    CallsThreadRunInsteadOfStart (observed True True .run) () ∧ ¬ IncorrectSynchronization p initial := by
  refine ⟨⟨trivial,trivial,rfl⟩, ?_⟩
  rintro ⟨_,_,_,_,_,_,shared,_⟩
  exact privateWork shared

end CWE.ThreadDispatch
