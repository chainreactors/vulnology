import Vulnology.CWE.CodeResourceAccess

namespace CWE

/-- The name actually identifies this variable at run time in the same
namespace and occurrence as the deficient access restriction. -/
def ImproperControlOfDynamicallyIdentifiedVariables (a : CodeResourceAccess R)
    (identifies : N → R → Prop) (r : R) : Prop :=
  (∃ name, identifies name r) ∧ a.unrestricted r

theorem CodeResourceAccess.static_binding {a : CodeResourceAccess R} {identifies : N → R → Prop} {r : R}
    (fixed : ∀ n, ¬ identifies n r) : ¬ ImproperControlOfDynamicallyIdentifiedVariables a identifies r := by
  rintro ⟨⟨n,dynamic⟩,_⟩
  exact fixed n dynamic

end CWE
