import Vulnology.Mod.PathRestriction
import Vulnology.Theories.DataTransform
import Vulnology.CWE.PathAliases

/-! A request fixes namespace, version, filesystem/API behavior and the actual
resolution occurrence. `aliases` is an approved path-spelling manipulation
identifying the same object, not arbitrary equal-looking strings or two uses
from different snapshots. It may describe a particular result of a relational
resolver; uniqueness of every name's results is not assumed. -/
namespace CWE

universe u v

structure PathEquivalence (Request : Type u) (Resource : Type v) extends PathAliases Request Resource where
  discloses : Request → String → Resource → Prop
  disclosureBinding : ∀ request name target,
    discloses request name target → reference.uses request name target

end CWE
