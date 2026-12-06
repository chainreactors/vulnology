import Vulnology.CWE.AccessControl

namespace CWE.SqlKey

/-- One database operation fixes the table and deployment. A row identity
includes its table. The SQL execution and what the actor can actually access
are separate facts, including when a second predicate filters the result. -/
structure Statement (Actor Key Row : Type) where
  access : KeyAccess Actor Key Row
  primary : Key → Row → Prop
  bound : Key → Prop
  inTable : Row → Prop

def Statement.candidate (m : Statement A K R) (row : R) : Prop :=
  m.inTable row ∧ m.primary m.access.replacement row ∧ m.bound m.access.replacement ∧
  m.access.selects m.access.replacement row ∧ ¬ m.access.entitled row

end CWE.SqlKey

namespace CWE

def UserControlledSqlPrimaryKey (m : SqlKey.Statement A K R) (row : R) : Prop :=
  m.access.inScope ∧ m.access.original ≠ m.access.replacement ∧
  m.access.canModify m.access.original m.access.replacement ∧ m.candidate row ∧ m.access.accessible m.access.replacement row

namespace SqlKey

theorem to_639 {m : Statement A K R} {row} (bad : UserControlledSqlPrimaryKey m row)
    (owned : ∃ owner, m.access.belongsTo row owner ∧ owner ≠ m.access.actor) :
    UserControlledKeyBypass m.access row := by
  obtain ⟨scope, changed, control, ⟨_, _, _, selected, denied⟩, delivered⟩ := bad
  exact ⟨scope, changed, control, selected, owned, denied, delivered⟩

theorem filtered {m : Statement A K R} (gate : ∀ k row, m.access.accessible k row → m.access.entitled row)
    (row : R) : ¬ UserControlledSqlPrimaryKey m row := by
  rintro ⟨_, _, _, ⟨_, _, _, _, denied⟩, delivered⟩
  exact denied (gate _ _ delivered)

theorem literal {m : Statement A K R} (fixed : m.access.original = m.access.replacement)
    (row : R) : ¬ UserControlledSqlPrimaryKey m row := fun bad => bad.2.1 fixed

/-- A protected administrative row can lack any individual owner. -/
def restricted : Statement Unit Bool Unit where
  access := ⟨(), True, false, true, fun _ _ => True, fun key _ => key = true,
    fun _ _ => False, fun _ => False, fun key _ => key = true⟩
  primary key _ := key = true
  bound key := key = true
  inTable _ := True

theorem protected_without_owner : UserControlledSqlPrimaryKey restricted () ∧ ¬ UserControlledKeyBypass restricted.access () := by
  refine ⟨⟨trivial,by decide,trivial,⟨trivial,rfl,rfl,rfl,id⟩,rfl⟩, ?_⟩
  rintro ⟨_, _, _, _, ⟨_, owner, _⟩, _⟩
  exact owner

end SqlKey
end CWE
