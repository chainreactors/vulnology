import Vulnology.CWE.SynchronizationModel
import Vulnology.CWE.CWE691ControlFlowManagement

namespace CWE.SynchronizationProtocol

variable {M E R A L : Type}

def controlPaths (p : SynchronizationProtocol M E R A)
    (observe : List E → M → Option (List L)) (permits : M → List L → Prop) : ControlFlow.Model M Unit Unit L where
  inScope := fun _ => True
  specified := fun _ _ _ => True
  performs := fun initial _ _ path => ∃ events final,
    TransitionSystem.Runs p.step initial events final ∧ observe events final = some path
  conforms := fun initial _ _ path => permits initial path

theorem unsafeSynchronization_implies_pathViolation {p : SynchronizationProtocol M E R A} {initial}
    {observe : List E → M → Option (List L)} {permits : M → List L → Prop}
    (unsafeState : ImproperSynchronization p initial)
    (recorded : ∀ events final, TransitionSystem.Runs p.step initial events final → ¬ p.Safe final →
      ∃ path, observe events final = some path)
    (protects : ∀ events final path, TransitionSystem.Runs p.step initial events final →
      observe events final = some path → permits initial path → p.Safe final) :
    InsufficientControlFlowManagement (p.controlPaths observe permits) initial := by
  obtain ⟨events, final, run, unsafeState⟩ := unsafeState
  obtain ⟨path, seen⟩ := recorded events final run unsafeState
  exact ⟨trivial, (), (), path, trivial, ⟨events, final, run, seen⟩,
    fun permitted => unsafeState (protects events final path run seen permitted)⟩

end CWE.SynchronizationProtocol
