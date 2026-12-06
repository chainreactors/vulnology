import Vulnology.Mod.PathEquivalence
import Vulnology.CWE.DirectoryParentPaths
import Vulnology.CWE.ParentCancellationInput

/-! CWE-57, Variant. A protected realdir/filename is accessed through an
externally constructed fakedir/../realdir/filename. Unauthorized actions need
not disclose contents; the taxonomy parent 41 requires additional evidence. -/
namespace CWE

abbrev ParentCancellationBypass (m : ParentCancellationInput Request Resource) (request : Request) : Prop :=
  m.protection.reference.inScope request ∧ ∃ form target,
    m.externallyConstructed request form.alternative ∧ m.cancels request form target ∧
      m.protection.Bypass request form.protectedName form.alternative target

theorem parentCancellationBypass_implies_aliasProtectionBypass
    {m : ParentCancellationInput Request Resource} {request : Request}
    (h : ParentCancellationBypass m request) : AliasProtectionBypass m.protection request := by
  rcases h with ⟨scope, form, target, _, _, bypass⟩
  exact ⟨scope, form.protectedName, form.alternative, target, bypass⟩

theorem safeAliasProtection_excludes_parentCancellationBypass
    {m : ParentCancellationInput Request Resource} {request : Request}
    (safe : ¬ AliasProtectionBypass m.protection request) : ¬ ParentCancellationBypass m request :=
  fun h => safe (parentCancellationBypass_implies_aliasProtectionBypass h)

end CWE
