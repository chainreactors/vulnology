import Vulnology.CWE.AssociationList
import Vulnology.CWE.Decision

namespace CWE

/-- A caller that checks key uniqueness as a validity criterion. This is a
separate decision from looking up all matching entries in an association list. -/
abbrev uniqueKeyCheck [DecidableEq K] (entries : List (K × V)) : Option Bool :=
  some (decide (entries.map Prod.fst).Nodup)

theorem duplicate_keys_mistaken_for_error [DecidableEq K] (entries : List (K × V))
    (duplicate : DuplicateKeyInAssociativeList entries) {admissible : Prop} (allowed : admissible) :
    uniqueKeyCheck entries = some false ∧ ¬ Decision.Correct admissible (uniqueKeyCheck entries) := by
  have rejects : uniqueKeyCheck entries = some false := by
    simpa [uniqueKeyCheck] using duplicate
  exact ⟨rejects, fun correct => Decision.rejected_implies_not_property correct rejects allowed⟩

theorem unique_key_contract [DecidableEq K] (entries : List (K × V)) :
    Decision.Correct (entries.map Prod.fst).Nodup (uniqueKeyCheck entries) := Decision.correct_decide _

end CWE
