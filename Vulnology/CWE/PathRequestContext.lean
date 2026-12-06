import Vulnology.Mod.PathRestriction

/-! Reindex an existing path policy by an explicit request projection. This
preserves all resolution/use bindings and the directory-policy equivalence. -/
namespace CWE

universe u v w x

def PathRestriction.reindex {Request : Type u} {Resource : Type v} {Directory : Type w}
    {Input : Type x} (m : PathRestriction Request Resource Directory) (project : Input → Request) :
    PathRestriction Input Resource Directory where
  reference := {
    inScope := fun input => m.reference.inScope (project input)
    supplied := fun input => m.reference.supplied (project input)
    resolves := fun input => m.reference.resolves (project input)
    intended := fun input => m.reference.intended (project input)
    uses := fun input => m.reference.uses (project input) }
  root := fun input => m.root (project input)
  beneath := m.beneath
  directoryPolicy := fun input => m.directoryPolicy (project input)
  externallyConstructed := fun input => m.externallyConstructed (project input)
  specialResolution := fun input => m.specialResolution (project input)
  parentTraversal := fun input => m.parentTraversal (project input)
  baseRedirection := fun input => m.baseRedirection (project input)

theorem reindexedPathTraversal_iff
    {m : PathRestriction Request Resource Directory} {project : Input → Request} {input : Input} :
    PathTraversal (m.reindex project) input ↔ PathTraversal m (project input) := Iff.rfl

end CWE
