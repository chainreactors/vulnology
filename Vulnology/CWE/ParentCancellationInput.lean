import Vulnology.Mod.PathEquivalence
import Vulnology.CWE.DirectoryParentPaths
import Vulnology.CWE.PathNameProtection

/-! The external spelling is recorded before interpretation. Approved normal
components and actual cancellation bind the fakedir/../ mechanism to the same
protected object. A textual parent component alone does not establish this. -/
namespace CWE

namespace ParentPathSyntax

structure Cancellation where
  before : List Char
  fake : List Char
  real : List Char
  filename : List Char
  separator : Separator
  deriving DecidableEq, BEq

def Cancellation.protectedName (form : Cancellation) : String :=
  String.mk (form.before ++ form.real ++ [form.separator.character] ++ form.filename)

def Cancellation.alternative (form : Cancellation) : String :=
  (Occurrence.mk (form.before ++ form.fake ++ [form.separator.character]) form.separator
    (form.real ++ [form.separator.character] ++ form.filename)).render

def Cancellation.AtBoundary (form : Cancellation) : Prop :=
  form.before = [] ∨ form.before.getLast? = some form.separator.character

end ParentPathSyntax

universe u v

structure ParentCancellationInput (Request : Type u) (Resource : Type v) where
  protection : PathNameProtection Request Resource
  externallyConstructed : Request → String → Prop
  approvedComponent : Request → ParentPathSyntax.Separator → List Char → Prop
  componentBinding : ∀ request separator name,
    approvedComponent request separator name → ParentPathSyntax.NormalName separator name
  cancels : Request → ParentPathSyntax.Cancellation → Resource → Prop
  cancellationBinding : ∀ request form target, cancels request form target →
    form.AtBoundary ∧ approvedComponent request form.separator form.fake ∧
    approvedComponent request form.separator form.real ∧
    approvedComponent request form.separator form.filename ∧
    protection.aliases request form.protectedName form.alternative target

end CWE
