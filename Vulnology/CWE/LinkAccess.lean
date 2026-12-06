import Vulnology.Mod.ReferenceResolution
import Vulnology.Theories.DataTransform

/-! A request fixes the filesystem/API, policy and resolution occurrence.
The entry encountered in the actual trace can be an intermediate directory;
its identity is not inferred from the spelling of the original filename. -/
namespace CWE

universe u v w x

namespace LinkAccess

inductive Platform where
  | unix | windows | other
  deriving DecidableEq, BEq

inductive Kind where
  | hard | symbolic | shortcut | junction | mountPoint
  deriving DecidableEq, BEq

end LinkAccess

structure LinkAccess (Request : Type u) (Name : Type v) (Resource : Type w) (Link : Type x) where
  reference : ReferenceResolution Request Name Resource
  platform : Request → LinkAccess.Platform
  kind : Request → Link → LinkAccess.Kind
  entryAt : Request → Name → Link → Prop
  traverses : Request → Name → Name → Link → Resource → Prop
  traceBinding : ∀ request original location link target,
    traverses request original location link target → entryAt request location link
  resolutionBinding : ∀ request original location link target,
    traverses request original location link target → reference.resolves request original target
  attempts : Request → Name → Resource → Prop
  useBinding : ∀ request name target,
    reference.uses request name target → attempts request name target

abbrev LinkAccess.Failure (m : LinkAccess Request Name Resource Link)
    (classifies : LinkAccess.Platform → LinkAccess.Kind → Prop)
    (operation : Request → Name → Resource → Prop) (request : Request) : Prop :=
  m.reference.inScope request ∧ ∃ original location link target,
    m.reference.supplied request original ∧ operation request original target ∧
      m.traverses request original location link target ∧
        classifies (m.platform request) (m.kind request link) ∧ ¬ m.reference.intended request target

theorem linkFailure_weaken
    {m : LinkAccess Request Name Resource Link} {first second : LinkAccess.Platform → LinkAccess.Kind → Prop}
    {operation other : Request → Name → Resource → Prop} {request : Request}
    (classifies : ∀ platform kind, first platform kind → second platform kind)
    (operations : ∀ name target, operation request name target → other request name target)
    (h : m.Failure first operation request) : m.Failure second other request := by
  rcases h with ⟨scope, original, location, link, target, supplied, operated, trace, kind, outside⟩
  exact ⟨scope, original, location, link, target, supplied, operations _ _ operated,
    trace, classifies _ _ kind, outside⟩

theorem intendedLinkOperations_exclude_failure
    {m : LinkAccess Request Name Resource Link} {operation : Request → Name → Resource → Prop}
    (intended : ∀ request name target, operation request name target → m.reference.intended request target)
    (classifies : LinkAccess.Platform → LinkAccess.Kind → Prop) (request : Request) :
    ¬ m.Failure classifies operation request := by
  rintro ⟨_, original, _, _, target, _, operated, _, _, outside⟩
  exact outside (intended request original target operated)

theorem usedLinkFailure_implies_incorrectResolution
    {m : LinkAccess Request Name Resource Link} {classifies : LinkAccess.Platform → LinkAccess.Kind → Prop}
    {request : Request} (h : m.Failure classifies m.reference.uses request) :
    IncorrectlyResolvedReference m.reference request := by
  rcases h with ⟨scope, original, location, link, target, supplied, used, trace, _, outside⟩
  exact ⟨scope, original, target, supplied,
    m.resolutionBinding _ _ _ _ _ trace, used, outside⟩

end CWE
