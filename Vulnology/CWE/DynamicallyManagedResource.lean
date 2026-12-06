import Vulnology.CWE.CodeResourceAccess

namespace CWE

def ImproperControlOfDynamicallyManagedCodeResources (a : CodeResourceAccess R) (managed : R → Prop) (r : R) : Prop :=
  managed r ∧ a.unrestricted r

theorem CodeResourceAccess.confined {a : CodeResourceAccess R} {managed : R → Prop} {r : R}
    (reads : a.read.effective r → a.read.intended r) (writes : a.write.effective r → a.write.intended r) :
    ¬ ImproperControlOfDynamicallyManagedCodeResources a managed r := by
  rintro ⟨_,⟨_,denied,provided⟩ | ⟨_,denied,provided⟩⟩
  · exact denied (reads provided)
  · exact denied (writes provided)

end CWE
