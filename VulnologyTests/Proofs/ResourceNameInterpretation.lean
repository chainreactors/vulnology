import Vulnology.CWE.ResourceNameInterpretation

namespace VulnologyTests.Proofs.ResourceNameInterpretation

theorem case_99_interpretation_to_74 : (
open CWE CWE.ResourceNaming.Examples in ImproperControlOfResourceIdentifiers (names true true none none) () ∧ DownstreamInjection (consumer true) ()
) :=
CWE.ResourceNaming.Examples.interpreted true rfl

theorem case_99_ordinary_lookup_without_74 : (
open CWE CWE.ResourceNaming.Examples in ImproperControlOfResourceIdentifiers (names true true none none) () ∧ ¬ DownstreamInjection (consumer false) ()
) :=
CWE.ResourceNaming.Examples.ordinary

theorem case_641_returned_without_downstream_interpretation : (
open CWE CWE.ResourceNaming.Examples in ∃ s : SpecialElementFlow Unit Unit Bool, ImproperRestrictionOfResourceNames (names false true none none) () ∧ (∀ wire, ¬ s.flow.produced () wire) ∧ ¬ DownstreamInjection s ()
) :=
CWE.ResourceNaming.Examples.returned_without_downstream

end VulnologyTests.Proofs.ResourceNameInterpretation
