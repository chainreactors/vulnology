import Vulnology.Mod.PathEquivalence
import Vulnology.CWE.DirectoryParentPaths

/-! Name-based protection is distinct from the intended resource policy. A
rejected protected spelling and an admitted equivalent spelling refer to the
same object, request and operation. Merely recognizing an alias is no bypass. -/
namespace CWE

universe u v

structure PathNameProtection (Request : Type u) (Resource : Type v) extends PathAliases Request Resource where
  permits : Request → String → Resource → Prop
  useBinding : ∀ request name target, reference.uses request name target → permits request name target

abbrev PathNameProtection.Bypass (m : PathNameProtection Request Resource)
    (request : Request) (original alternative : String) (target : Resource) : Prop :=
  m.aliases request original alternative target ∧ ¬ m.permits request original target ∧
    m.reference.supplied request alternative ∧ m.reference.uses request alternative target ∧
      ¬ m.reference.intended request target

abbrev AliasProtectionBypass (m : PathNameProtection Request Resource) (request : Request) : Prop :=
  m.reference.inScope request ∧ ∃ original alternative target, m.Bypass request original alternative target

theorem aliasProtectionBypass_implies_incorrectResolution
    {m : PathNameProtection Request Resource} {request : Request}
    (h : AliasProtectionBypass m request) : IncorrectlyResolvedReference m.reference request := by
  rcases h with ⟨scope, original, alternative, target, alias, _, supplied, used, outside⟩
  exact ⟨scope, alternative, target, supplied, (m.aliasBinding _ _ _ _ alias).2.2, used, outside⟩

theorem intendedUses_exclude_aliasProtectionBypass
    {m : PathNameProtection Request Resource}
    (intended : ∀ request name target, m.reference.uses request name target → m.reference.intended request target)
    (request : Request) : ¬ AliasProtectionBypass m request := by
  rintro ⟨_, _, name, target, _, _, _, used, outside⟩
  exact outside (intended request name target used)

def PathNameProtection.withDisclosure (m : PathNameProtection Request Resource)
    (discloses : Request → String → Resource → Prop)
    (binding : ∀ request name target, discloses request name target → m.reference.uses request name target) :
    PathEquivalence Request Resource where
  toPathAliases := m.toPathAliases
  discloses := discloses
  disclosureBinding := binding

theorem disclosedUses_lift_aliasProtectionBypass
    {m : PathNameProtection Request Resource} {request : Request}
    {discloses : Request → String → Resource → Prop}
    {binding : ∀ request name target, discloses request name target → m.reference.uses request name target}
    (h : AliasProtectionBypass m request)
    (reads : ∀ name target, m.reference.uses request name target → discloses request name target) :
    PathEquivalenceDisclosure (m.withDisclosure discloses binding) request := by
  rcases h with ⟨scope, original, alternative, target, alias, _, supplied, used, outside⟩
  exact ⟨scope, original, alternative, target, alias, supplied, reads _ _ used, outside⟩

end CWE
