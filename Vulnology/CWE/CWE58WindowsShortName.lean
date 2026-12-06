import Vulnology.Mod.PathEquivalence
import Vulnology.CWE.DirectoryParentPaths
import Vulnology.CWE.ShortNameInput

/-! CWE-58, Variant. Protection rejects a Windows long filename while an
actual assigned equivalent short 8.3 name admits access to the same resource. -/
namespace CWE

abbrev WindowsShortNameBypass (m : ShortNameInput Request Resource) (request : Request) : Prop :=
  m.protection.reference.inScope request ∧ ∃ longName shortName target,
    m.assigned request longName shortName target ∧ m.protection.Bypass request longName shortName target

theorem windowsShortNameBypass_implies_aliasProtectionBypass
    {m : ShortNameInput Request Resource} {request : Request}
    (h : WindowsShortNameBypass m request) : AliasProtectionBypass m.protection request := by
  rcases h with ⟨scope, longName, shortName, target, _, bypass⟩
  exact ⟨scope, longName, shortName, target, bypass⟩

theorem noShortNameAssignments_exclude_windowsShortNameBypass
    {m : ShortNameInput Request Resource} {request : Request}
    (noneAssigned : ∀ longName shortName target, ¬ m.assigned request longName shortName target) :
    ¬ WindowsShortNameBypass m request := by
  rintro ⟨_, longName, shortName, target, assigned, _⟩
  exact noneAssigned _ _ _ assigned

theorem safeAliasProtection_excludes_windowsShortNameBypass
    {m : ShortNameInput Request Resource} {request : Request}
    (safe : ¬ AliasProtectionBypass m.protection request) : ¬ WindowsShortNameBypass m request :=
  fun h => safe (windowsShortNameBypass_implies_aliasProtectionBypass h)

end CWE
