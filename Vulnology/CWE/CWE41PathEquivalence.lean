import Vulnology.Mod.PathRestriction
import Vulnology.Theories.DataTransform
import Vulnology.CWE.PathAliases
import Vulnology.CWE.PathEquivalence

/-! CWE-41, Base. A manipulated alternative path name identifies the same
object, and its actual contents are disclosed outside the intended policy.
An alias alone, a directory escape, or an attempted read is insufficient. -/
namespace CWE

abbrev PathEquivalenceDisclosure (m : PathEquivalence Request Resource) (request : Request) : Prop :=
  m.reference.inScope request ∧ ∃ original alternative target,
    m.aliases request original alternative target ∧ m.reference.supplied request alternative ∧
      m.discloses request alternative target ∧ ¬ m.reference.intended request target

theorem pathEquivalenceDisclosure_implies_incorrectResolution
    {m : PathEquivalence Request Resource} {request : Request}
    (h : PathEquivalenceDisclosure m request) : IncorrectlyResolvedReference m.reference request := by
  rcases h with ⟨scope, original, alternative, target, alias, supplied, disclosed, outside⟩
  exact ⟨scope, alternative, target, supplied, (m.aliasBinding _ _ _ _ alias).2.2,
    m.disclosureBinding _ _ _ disclosed, outside⟩

theorem intendedDisclosures_exclude_pathEquivalence
    {m : PathEquivalence Request Resource}
    (intended : ∀ request name target, m.discloses request name target → m.reference.intended request target)
    (request : Request) : ¬ PathEquivalenceDisclosure m request := by
  rintro ⟨_, _, alternative, target, _, _, disclosed, outside⟩
  exact outside (intended request alternative target disclosed)

theorem noDisclosure_excludes_pathEquivalence
    {m : PathEquivalence Request Resource} {request : Request}
    (notDisclosed : ∀ name target, ¬ m.discloses request name target) :
    ¬ PathEquivalenceDisclosure m request := by
  rintro ⟨_, _, alternative, target, _, _, disclosed, _⟩
  exact notDisclosed alternative target disclosed

end CWE
