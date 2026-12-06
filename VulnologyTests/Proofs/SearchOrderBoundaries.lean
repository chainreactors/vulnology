import Vulnology.CWE.SearchOrderBoundaries

namespace VulnologyTests.Proofs.SearchOrderBoundaries

theorem case_426_without_exposure : (
open CWE SearchOrder in UntrustedSearchPath (pair Examples.rotating) Examples.author Examples.glossary () ∧ ¬ ExposureOfResourceToWrongSphere Examples.approved ()
) :=
CWE.SearchOrder.Examples.path_without_exposure

theorem case_427_without_exposure : (
open CWE SearchOrder in UncontrolledSearchPathElement (pair Examples.fixed) Examples.editing () ∧ ¬ ExposureOfResourceToWrongSphere Examples.approved ()
) :=
CWE.SearchOrder.Examples.element_without_exposure

theorem case_427_fixed_without_426 : (
open CWE SearchOrder in UncontrolledSearchPathElement (pair Examples.fixed) Examples.editing () ∧ ¬ UntrustedSearchPath (pair Examples.fixed) Examples.author Examples.glossary ()
) :=
CWE.SearchOrder.Examples.distinct_controls

end VulnologyTests.Proofs.SearchOrderBoundaries
