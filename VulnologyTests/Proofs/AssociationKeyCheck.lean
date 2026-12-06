import Vulnology.CWE.AssociationKeyCheck

namespace VulnologyTests.Proofs.AssociationKeyCheck

theorem case_462_allowed_duplicate_reported_as_error : (
open CWE in ∀ {K V : Type} [DecidableEq K] (entries : List (K × V)), DuplicateKeyInAssociativeList entries → ∀ {admissible : Prop}, admissible → uniqueKeyCheck entries = some false ∧ ¬ Decision.Correct admissible (uniqueKeyCheck entries)
) :=
CWE.duplicate_keys_mistaken_for_error

theorem case_462_unique_key_contract : (
open CWE in ∀ {K V : Type} [DecidableEq K] (entries : List (K × V)), Decision.Correct (entries.map Prod.fst).Nodup (uniqueKeyCheck entries)
) :=
CWE.unique_key_contract

end VulnologyTests.Proofs.AssociationKeyCheck
