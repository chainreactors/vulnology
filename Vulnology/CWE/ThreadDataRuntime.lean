import VulnologyExamples.SynchronizationExamples
import Vulnology.CWE.ThreadSharedData
import Vulnology.CWE.SynchronizationInterpretation

namespace CWE.ThreadDataRuntime

open SynchronizationRuntime SynchronizationInterpretation SynchronizationExamples

def participants (task : Task) : ThreadSharedData Resource Actor where
  datum _ := True
  peers r a b := task.enabled a = true ∧ task.enabled b = true ∧ task.target a = r ∧ task.target b = r

abbrev violation (operation : StepOperation) (task : Task) (cells : Cells) :=
  UnsynchronizedAccessToSharedData (participants task) (protocol operation task) (initial cells)

theorem reference (task cells) : ¬ violation (step .reference) task cells :=
  ThreadSharedData.excluded_by_protocol (reference_no_820 task cells) (reference_no_821 task cells)

theorem missing : violation (step .missing) sharedTask zeroCells := by
  refine ⟨[.first],_,execute_runs _ _ _ _, .primary,.first,.second,?_,Or.inl ?_⟩
  · exact ⟨trivial,trivial,by decide,⟨rfl,rfl,rfl,rfl⟩,by decide,rfl,⟨rfl,rfl,rfl⟩⟩
  · exact fun attempted => Bool.noConfusion attempted.2

end CWE.ThreadDataRuntime
