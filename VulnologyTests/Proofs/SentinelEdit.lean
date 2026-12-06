import Vulnology.CWE.SentinelEdit

namespace VulnologyTests.Proofs.SentinelEdit

theorem case_463_464_preserved_markers : (
open CWE in ∀ {E S T K : Type} {m : SentinelEdit E S T K} {e : E}, m.edit.Equivalent e → ¬ DeletionOfDataStructureSentinel m e ∧ ¬ AdditionOfDataStructureSentinel m e
) :=
CWE.no_sentinel_change_of_equivalent

theorem sentinel_protected_members : (
open CWE in ∀ {E S T K : Type} {m : SentinelEdit E S T K} {e : E},
  (∀ k, m.keep e k → m.edit.sourceMeaning e (m.edit.transformation.input e) k →
    m.edit.targetMeaning e (m.edit.transformation.output e) k) →
  (∀ k, m.forbidNew e k → m.edit.targetMeaning e (m.edit.transformation.output e) k →
    m.edit.sourceMeaning e (m.edit.transformation.input e) k) →
  ¬ DeletionOfDataStructureSentinel m e ∧ ¬ AdditionOfDataStructureSentinel m e
) :=
CWE.SentinelEdit.protected_members

end VulnologyTests.Proofs.SentinelEdit
