import Vulnology.CWE.ParentPaths

/-! Directory context is parsed under the approved source grammar. A normal
component cannot be invented from an empty name, a navigation component or a
name containing its own separator. Other platform delimiters remain host rules. -/
namespace CWE

namespace ParentPathSyntax

def NormalName (separator : Separator) (name : List Char) : Prop :=
  name ≠ [] ∧ name ≠ ['.'] ∧ name ≠ ['.', '.'] ∧ separator.character ∉ name

def Occurrence.DirectoryBefore (valid : Separator → List Char → Prop) (occurrence : Occurrence) : Prop :=
  ∃ stem directory, valid occurrence.separator directory ∧
    occurrence.before = stem ++ [occurrence.separator.character] ++ directory ++ [occurrence.separator.character]

theorem directoryBefore_implies_preceded {valid : Separator → List Char → Prop} {occurrence : Occurrence}
    (h : occurrence.DirectoryBefore valid) : occurrence.Preceded := by
  rcases h with ⟨stem, directory, _, before⟩
  unfold Occurrence.Preceded
  rw [before]
  exact List.getLast?_concat

end ParentPathSyntax

universe u v w

structure DirectoryParentInput (Request : Type u) (Resource : Type v) (Directory : Type w) where
  parent : ParentPathInput Request Resource Directory
  approvedName : Request → ParentPathSyntax.Separator → List Char → Prop
  normalBinding : ∀ request separator name,
    approvedName request separator name → ParentPathSyntax.NormalName separator name

abbrev DirectoryParentInput.Traversal (m : DirectoryParentInput Request Resource Directory)
    (separator : ParentPathSyntax.Separator) (request : Request) : Prop :=
  m.parent.Traversal separator (ParentPathSyntax.Occurrence.DirectoryBefore (m.approvedName request)) request

theorem directoryParentTraversal_implies_precededParent
    {m : DirectoryParentInput Request Resource Directory} {separator : ParentPathSyntax.Separator} {request : Request}
    (h : m.Traversal separator request) :
    m.parent.Traversal separator ParentPathSyntax.Occurrence.Preceded request :=
  parentInputTraversal_weaken_context (fun _ => ParentPathSyntax.directoryBefore_implies_preceded) h

end CWE
