import Vulnology.CWE.WebRedirect
import Vulnology.CWE.CWE705ControlFlowScoping
import Vulnology.CWE.ControlFlowImplementation
import Vulnology.CWE.CWE664ResourceControl

namespace CWE.WebRedirect

theorem scope_after_send (run : HandlerRun L S) (permitted : Option S → Prop)
    (mustExit : ∀ s, ¬ permitted (some s)) (ear : ExecutionAfterRedirect run) :
    IncorrectControlFlowScoping (ControlResume.Observation.mk () (.completed : ControlResume.Trigger Unit)
      run.firstAfterSend permitted).model () := by
  apply (ControlResume.Observation.incorrect_iff _).mpr
  cases h : run.firstAfterSend with
  | none => simp [ExecutionAfterRedirect, h] at ear
  | some s => exact mustExit s

/-- The actual redirect run must follow the path, and every feasible traversal
of that path must continue after a redirect in violation of its own contract. -/
theorem incorrect_path (m : ControlFlowImplementation I (HandlerRun L S) P) (i : I) (run : HandlerRun L S)
    (path : P) (active : m.calculation.inScope i) (actual : m.calculation.produced i run)
    (traverses : m.follows i run path) (ear : ExecutionAfterRedirect run)
    (samePath : ∀ i' b, m.calculation.inScope i' → m.calculation.produced i' b → m.follows i' b path →
      ExecutionAfterRedirect run → ExecutionAfterRedirect b)
    (mustExit : ∀ i' b, ExecutionAfterRedirect b → ¬ m.calculation.correct i' b) :
    AlwaysIncorrectControlFlowImplementation m :=
  ⟨path, ⟨i,run,active,actual,traverses⟩,
    fun i' b activeScope produced follows => mustExit i' b (samePath i' b activeScope produced follows ear)⟩

end CWE.WebRedirect

namespace CWE.ControlledReference

theorem uncontrolled_resource (m : ControlledReference O N R) (o : O)
    (p : ResourceProtocol S E R) (start : S)
    (useState : ∀ n r, m.reference.uses o n r → ∃ events final,
      TransitionSystem.Runs p.step start events final ∧ p.inScope final r ∧
        (p.controlled final r → m.reference.intended o r))
    (outside : ExternallyControlledReferenceToAnotherSphere m o) : ImproperResourceControl p start := by
  obtain ⟨n, r, _, _, _, _, used, denied⟩ := outside
  obtain ⟨events, final, ran, activeScope, policy⟩ := useState n r used
  exact ⟨events, final, ran, fun safe => denied (policy (safe r activeScope))⟩

end CWE.ControlledReference
