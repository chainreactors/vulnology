import VulnologyExamples.PathOutputBufferExamples

namespace VulnologyTests.Proofs.PathOutputBufferExamples

theorem case_785_maximum_in_domain : (
open CWE CWE.PathOutput in ∀ (ok : Bool) (capacity maximum : Nat), PathManipulationWithoutMaximumBuffer (Examples.call ok) (Examples.buffers capacity maximum) () ↔ capacity < maximum
) :=
CWE.PathOutput.Examples.exact_size

theorem case_785_refusal_without_write : (
open CWE CWE.PathOutput in PathManipulationWithoutMaximumBuffer (Examples.call false) (Examples.buffers 3 4) () ∧ ¬ OutOfBoundsWrite Examples.noWrites () ∧ ¬ UseOfPotentiallyDangerousFunction (Examples.call false) () ∧ ¬ ImproperInputValidation (validation (Examples.call false) (Examples.buffers 3 4) Examples.noValidation) ()
) :=
CWE.PathOutput.Examples.refused

end VulnologyTests.Proofs.PathOutputBufferExamples
