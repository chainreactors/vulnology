import Vulnology.CWE.DescriptorBindingTrace
import Vulnology.CWE.DescriptorCloseTrace
import Vulnology.Theories.CheckedAssessment

namespace CWE.DescriptorLifetimeSource

open DescriptorRuntime ResourceTrace

abbrev Observation.afterClose (o : Observation) := AfterClose o.records o.descriptor o.moment

def assess (run : ActualRun) (k : Key) (site : Nat) : Except Error Bool :=
  (inspect run k site).map (fun o => decide o.afterClose)

theorem positive_iff (run k site) : assess run k site = .ok true ↔
    ∃ o, inspect run k site = .ok o ∧ o.afterClose :=
  CheckedAssessment.positive_iff _ _ _ (fun _ => decide_eq_true_iff)

theorem negative_iff (run k site) : assess run k site = .ok false ↔
    ∃ o, inspect run k site = .ok o ∧ ¬ o.afterClose :=
  CheckedAssessment.negative_iff _ _ _ (fun _ => decide_eq_true_iff)

theorem error_iff (run k site reason) : assess run k site = .error reason ↔
    inspect run k site = .error reason := CheckedAssessment.error_iff _ _ _

end CWE.DescriptorLifetimeSource
