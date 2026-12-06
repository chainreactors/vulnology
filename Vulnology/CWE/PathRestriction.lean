import Vulnology.Mod.ReferenceResolution

/-! Directory membership is a property of resolved resource identity, not a
spelling prefix. The path mechanism relations bind actual interpretation and
special-element effects to this same constructed path and resolution target.
They include construction/filtering effects and are not lexical classifiers. -/
namespace CWE

universe u v w

structure PathRestriction (Request : Type u) (Resource : Type v) (Directory : Type w) where
  reference : ReferenceResolution Request String Resource
  root : Request → Directory
  beneath : Directory → Resource → Prop
  directoryPolicy : ∀ request resource,
    reference.intended request resource ↔ beneath (root request) resource
  externallyConstructed : Request → String → Prop
  specialResolution : Request → String → Resource → Prop
  parentTraversal : Request → String → Resource → Prop
  baseRedirection : Request → String → Resource → Prop

abbrev PathRestriction.Escape (m : PathRestriction Request Resource Directory)
    (request : Request) (path : String) (target : Resource) : Prop :=
  m.reference.supplied request path ∧ m.externallyConstructed request path ∧
    m.specialResolution request path target ∧ m.reference.resolves request path target ∧
      ¬ m.beneath (m.root request) target

end CWE
