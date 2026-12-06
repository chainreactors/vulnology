import Vulnology.Mod.PathRestriction

namespace CWE.SelectedPathSource

open PathExamples (Location beneath resolve resolveRelative components rooted)

/-- Interpret the actual returned target of a directory selector. Resource use
is an independent relation: selecting a target does not perform a file operation.
The admitted resolver is the existing explicit slash-component model. -/
abbrev restriction (select : Location → Location → Option Location) (base : Location)
    (used : String → String → Location → Prop) : PathRestriction String Location Location where
  reference := {
    inScope := fun _ => True
    supplied := fun input path => path = input
    resolves := fun _ path target => select base (resolve base path) = some target
    intended := fun _ target => beneath base target
    uses := used }
  root := fun _ => base
  beneath := beneath
  directoryPolicy := by intro _ _; rfl
  externallyConstructed := fun input path => path = input
  specialResolution := fun _ path target => target ≠ path :: base
  parentTraversal := fun _ path target => ".." ∈ components path ∧
    beneath base (PathExamples.ignoringParents base path) ∧ target = resolve base path
  baseRedirection := fun _ path target => rooted path = true ∧
    beneath base (resolveRelative base path) ∧ target = resolve base path

/-- The same returned-target contract establishes confinement and intended
reference use, regardless of the independently supplied resource-use evidence. -/
theorem confinedSelection (select : Location → Location → Option Location) (base : Location)
    (confined : ∀ target returned, select base target = some returned → beneath base returned)
    (used : String → String → Location → Prop) (input : String) :
    ¬ PathTraversal (restriction select base used) input ∧
      ¬ IncorrectlyResolvedReference (restriction select base used).reference input := by
  constructor
  · apply confinedResolutions_exclude_pathTraversal
    intro _ path target _ _ selected
    exact confined (resolve base path) target selected
  · apply intendedReferenceUses_exclude_incorrectResolution
    intro _ path target _ _ selected _
    exact confined (resolve base path) target selected

end CWE.SelectedPathSource
