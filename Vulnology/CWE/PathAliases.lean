import Vulnology.Mod.ReferenceResolution

/-! Approved alternative path spellings identify the same object within one
request's namespace, snapshot and resolution occurrence. This contract does
not imply access, use, disclosure, or uniqueness of every resolution result. -/
namespace CWE

universe u v

structure PathAliases (Request : Type u) (Resource : Type v) where
  reference : ReferenceResolution Request String Resource
  aliases : Request → String → String → Resource → Prop
  aliasBinding : ∀ request original alternative target,
    aliases request original alternative target → original ≠ alternative ∧
      reference.resolves request original target ∧ reference.resolves request alternative target

end CWE
