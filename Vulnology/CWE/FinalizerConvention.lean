import Vulnology.CWE.ExplicitFinalization
import Vulnology.Mod.SourceConventions

namespace CWE.FinalizerCalls

def convention : Conventions.Rule (FinalizerCalls S) S Empty :=
  Conventions.reportedRule "no-explicit-external-finalization" .general externalSites

theorem approved (a : Conventions.Assessment (FinalizerCalls S) S Empty)
    (selected : convention ∈ a.approved) (bad : ExplicitCallToFinalize a.artifact) :
    InsufficientAdherenceToConventions a :=
  ⟨_, selected, rfl, (Conventions.reportedRule_violated_iff ..).mpr ((external_iff _).mpr bad)⟩

theorem without_convention :
    ∃ m : FinalizerCalls Nat, ExplicitCallToFinalize m ∧
      ¬ InsufficientAdherenceToConventions (⟨m, .sourceCode, []⟩ : Conventions.Assessment _ Nat Empty) := by
  refine ⟨⟨false, [7]⟩, ⟨rfl, 7, by simp⟩, ?_⟩
  rintro ⟨_, h, _⟩
  cases h

end CWE.FinalizerCalls
