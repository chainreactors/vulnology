import Vulnology.Core.Verify
import Vulnology.CWE.CWE36AbsolutePathTraversal

namespace Vulnology.Adapters.PathTraversal

open CWE Vulnology.Core

/-- Typed evidence for a pathname construction and resolution occurrence. -/
structure PathTraversalEvidence where
  inScope : Bool
  supplied : Bool
  externallyConstructed : Bool
  specialResolution : Bool
  resolves : Bool
  beneathRoot : Bool
  parentTraversal : Bool
  baseRedirection : Bool
  usedResource : Bool
  deriving DecidableEq, Repr

def PathTraversalEvidence.toPathRestriction (e : PathTraversalEvidence) :
    PathRestriction Unit Unit Unit where
  reference := {
    inScope := fun _ => e.inScope = true
    supplied := fun _ _ => e.supplied = true
    resolves := fun _ _ _ => e.resolves = true
    intended := fun _ _ => e.beneathRoot = true
    uses := fun _ _ _ => e.usedResource = true
  }
  root := fun _ => ()
  beneath := fun _ _ => e.beneathRoot = true
  directoryPolicy := fun _ _ => Iff.rfl
  externallyConstructed := fun _ _ => e.externallyConstructed = true
  specialResolution := fun _ _ _ => e.specialResolution = true
  parentTraversal := fun _ _ _ => e.parentTraversal = true
  baseRedirection := fun _ _ _ => e.baseRedirection = true

/-- CWE-22: Improper Limitation of a Pathname to a Restricted Directory ('Path Traversal'). -/
def checkPathTraversal (e : PathTraversalEvidence) : Bool :=
  e.inScope && e.supplied && e.externallyConstructed && e.specialResolution &&
    e.resolves && !e.beneathRoot

theorem checkPathTraversal_sound (e : PathTraversalEvidence) :
    checkPathTraversal e = true ↔ PathTraversal e.toPathRestriction () := by
  cases e with
  | mk inScope sup ext spec res ben par base used =>
    cases inScope <;> cases sup <;> cases ext <;> cases spec <;>
      cases res <;> cases ben <;>
      simp [checkPathTraversal, PathTraversal, PathRestriction.Escape,
        PathTraversalEvidence.toPathRestriction]

instance : DecidableWeakness PathTraversalEvidence (fun e => PathTraversal e.toPathRestriction ()) where
  check := checkPathTraversal
  sound := checkPathTraversal_sound

/-- CWE-23: Relative Path Traversal. -/
def checkRelativePathTraversal (e : PathTraversalEvidence) : Bool :=
  checkPathTraversal e && e.parentTraversal

theorem checkRelativePathTraversal_sound (e : PathTraversalEvidence) :
    checkRelativePathTraversal e = true ↔ RelativePathTraversal e.toPathRestriction () := by
  cases e with
  | mk inScope sup ext spec res ben par base used =>
    cases inScope <;> cases sup <;> cases ext <;> cases spec <;>
      cases res <;> cases ben <;> cases par <;>
      simp [checkRelativePathTraversal, checkPathTraversal, RelativePathTraversal,
        PathRestriction.Escape, PathTraversalEvidence.toPathRestriction]

instance : DecidableWeakness PathTraversalEvidence (fun e => RelativePathTraversal e.toPathRestriction ()) where
  check := checkRelativePathTraversal
  sound := checkRelativePathTraversal_sound

/-- CWE-36: Absolute Path Traversal. -/
def checkAbsolutePathTraversal (e : PathTraversalEvidence) : Bool :=
  checkPathTraversal e && e.baseRedirection

theorem checkAbsolutePathTraversal_sound (e : PathTraversalEvidence) :
    checkAbsolutePathTraversal e = true ↔ AbsolutePathTraversal e.toPathRestriction () := by
  cases e with
  | mk inScope sup ext spec res ben par base used =>
    cases inScope <;> cases sup <;> cases ext <;> cases spec <;>
      cases res <;> cases ben <;> cases base <;>
      simp [checkAbsolutePathTraversal, checkPathTraversal, AbsolutePathTraversal,
        PathRestriction.Escape, PathTraversalEvidence.toPathRestriction]

instance : DecidableWeakness PathTraversalEvidence (fun e => AbsolutePathTraversal e.toPathRestriction ()) where
  check := checkAbsolutePathTraversal
  sound := checkAbsolutePathTraversal_sound

theorem lift_23_to_22 {e : PathTraversalEvidence} (h : RelativePathTraversal e.toPathRestriction ()) :
    PathTraversal e.toPathRestriction () :=
  relativePathTraversal_implies_pathTraversal h

theorem lift_36_to_22 {e : PathTraversalEvidence} (h : AbsolutePathTraversal e.toPathRestriction ()) :
    PathTraversal e.toPathRestriction () :=
  absolutePathTraversal_implies_pathTraversal h

theorem lift_22_to_706 {e : PathTraversalEvidence} (h : PathTraversal e.toPathRestriction ())
    (hUsed : e.usedResource = true) :
    IncorrectlyResolvedReference e.toPathRestriction.reference () :=
  usedPathTraversal_implies_incorrectResolution h (fun _ _ _ => hUsed)

end Vulnology.Adapters.PathTraversal
