import Vulnology.Mod.PathEquivalence
import Vulnology.CWE.DirectoryParentPaths
import Vulnology.CWE.CWE57ParentCancellationEquivalence

/-! A Windows short-name assignment is actual filesystem metadata in the
request's namespace/snapshot. The host supplies the API/codepage-specific 8.3
interpretation; neither a tilde nor a generated candidate proves assignment. -/
namespace CWE

universe u v

structure ShortNameInput (Request : Type u) (Resource : Type v) where
  protection : PathNameProtection Request Resource
  windows : Request → Prop
  isLong : Request → String → Prop
  is83 : Request → String → Prop
  assigned : Request → String → String → Resource → Prop
  assignmentBinding : ∀ request longName shortName target, assigned request longName shortName target →
    windows request ∧ isLong request longName ∧ is83 request shortName ∧
      protection.aliases request longName shortName target

end CWE
