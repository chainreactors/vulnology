import VulnologyExamples.DtdEntityExamples

namespace VulnologyTests.Proofs.DtdEntityExamples

theorem case_776_counted_limit : (
open CWE in ∀ count allowance, ImproperRestrictionOfRecursiveEntityReferences (DtdEntityExamples.counted count allowance) () ↔ allowance < count
) :=
CWE.DtdEntityExamples.counted_iff

theorem case_776_before_allocation : (
open CWE in ImproperRestrictionOfRecursiveEntityReferences DtdEntityExamples.site () ∧ ¬ UncontrolledRecursion DtdEntityExamples.idle ((),())
) :=
CWE.DtdEntityExamples.before_allocation

theorem case_776_internal_only : (
open CWE in ImproperRestrictionOfRecursiveEntityReferences DtdEntityExamples.site () ∧ ¬ AsymmetricResourceConsumption (ResourceExchange.metered ((),()) ⟨(),.consumed,3⟩ 0 0 False False)
) :=
CWE.DtdEntityExamples.internal_only

end VulnologyTests.Proofs.DtdEntityExamples
