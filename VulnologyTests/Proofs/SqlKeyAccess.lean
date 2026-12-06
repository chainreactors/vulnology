import Vulnology.CWE.SqlKeyAccess

namespace VulnologyTests.Proofs.SqlKeyAccess

theorem case_566_to_639 : (
open CWE CWE.SqlKey in ∀ {A K R : Type} {m : Statement A K R} {row}, UserControlledSqlPrimaryKey m row → (∃ owner, m.access.belongsTo row owner ∧ owner ≠ m.access.actor) → UserControlledKeyBypass m.access row
) :=
CWE.SqlKey.to_639

theorem case_566_effective_policy : (
open CWE CWE.SqlKey in ∀ {A K R : Type} {m : Statement A K R}, (∀ k row, m.access.accessible k row → m.access.entitled row) → ∀ row, ¬ UserControlledSqlPrimaryKey m row
) :=
CWE.SqlKey.filtered

theorem case_566_fixed_key : (
open CWE CWE.SqlKey in ∀ {A K R : Type} {m : Statement A K R}, m.access.original = m.access.replacement → ∀ row, ¬ UserControlledSqlPrimaryKey m row
) :=
CWE.SqlKey.literal

theorem case_566_protected_nonpersonal_row : (
open CWE CWE.SqlKey in UserControlledSqlPrimaryKey restricted () ∧ ¬ UserControlledKeyBypass restricted.access ()
) :=
CWE.SqlKey.protected_without_owner

end VulnologyTests.Proofs.SqlKeyAccess
