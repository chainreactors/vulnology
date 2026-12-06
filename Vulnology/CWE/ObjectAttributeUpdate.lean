import Vulnology.CWE.CodeResourceAccess

namespace CWE

/-- One initialization or update input. The binding relates an attribute
specified for this object to the actual target of a write through that input. -/
structure AttributeUpdate (Object Field Resource : Type) where
  upstream : Prop
  specifies : Object → Field → Prop
  binds : Object → Field → Resource → Prop

def AttributeUpdate.selects (u : AttributeUpdate O F R) (o : O) (r : R) : Prop :=
  ∃ field other, u.specifies o field ∧ u.specifies o other ∧ field ≠ other ∧ u.binds o field r

def ImproperlyControlledModificationOfDynamicallyDeterminedObjectAttributes
    (a : CodeResourceAccess R) (u : AttributeUpdate O F R) (o : O) (r : R) : Prop :=
  u.upstream ∧ u.selects o r ∧ UnauthorizedAccess a.write r

theorem AttributeUpdate.single_field {a : CodeResourceAccess R} {u : AttributeUpdate O F R} {o : O} {r : R}
    (single : ∀ f g, u.specifies o f → u.specifies o g → f = g) :
    ¬ ImproperlyControlledModificationOfDynamicallyDeterminedObjectAttributes a u o r := by
  rintro ⟨_,⟨f,g,hf,hg,distinct,_⟩,_⟩
  exact distinct (single f g hf hg)

end CWE
