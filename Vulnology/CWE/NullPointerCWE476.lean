import Vulnology.CWE.NullPointer

/-! CWE-476, Base, Stable. The product actually dereferences an expected-valid
pointer which is NULL. A fault or known undefined outcome can be the result;
a successful load, a crash or an exploit is not required. -/
namespace CWE

abbrev NullPointerDereference (m : PointerDereference Site Pointer) (site : Site) : Prop :=
  m.inScope site ∧ ∃ pointer,
    m.dereferences site pointer ∧ m.expectedValid site pointer ∧ m.isNull pointer

theorem nonnullActualDereferences_exclude_nullPointerDereference
    {m : PointerDereference Site Pointer} {site}
    (nonnull : ∀ pointer, m.dereferences site pointer → m.expectedValid site pointer → ¬ m.isNull pointer) :
    ¬ NullPointerDereference m site := by
  rintro ⟨_, pointer, actual, expected, null⟩
  exact nonnull pointer actual expected null

end CWE
