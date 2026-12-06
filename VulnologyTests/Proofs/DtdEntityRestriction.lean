import Vulnology.CWE.DtdEntityRestriction

namespace VulnologyTests.Proofs.DtdEntityRestriction

theorem case_776_bounded_admission : (
open CWE in ∀ {S P : Type} {m : DtdAdmission S P} {s : S}, (∀ p n, m.admits s p → m.nestedCount p n → 0 < n → m.within s p n) → ¬ ImproperRestrictionOfRecursiveEntityReferences m s
) :=
@CWE.DtdAdmission.controlled

theorem case_776_no_recursive_definitions : (
open CWE in ∀ {S P : Type} {m : DtdAdmission S P} {s : S}, (∀ p n, m.admits s p → m.nestedCount p n → n = 0) → ¬ ImproperRestrictionOfRecursiveEntityReferences m s
) :=
@CWE.DtdAdmission.no_recursive_definitions

end VulnologyTests.Proofs.DtdEntityRestriction
