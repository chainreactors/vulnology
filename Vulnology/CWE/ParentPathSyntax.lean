import Vulnology.Mod.PathRestriction

/-! An occurrence records the original characters around one parent component.
Recognition and actual navigation are separate host obligations. -/
namespace CWE.ParentPathSyntax

inductive Separator where
  | slash | backslash
  deriving DecidableEq, BEq

def Separator.character : Separator → Char
  | .slash => '/'
  | .backslash => '\\'

structure Occurrence where
  before : List Char
  separator : Separator
  after : List Char
  deriving DecidableEq, BEq

def Occurrence.render (occurrence : Occurrence) : String :=
  String.mk (occurrence.before ++ ['.', '.', occurrence.separator.character] ++ occurrence.after)

def Occurrence.Preceded (occurrence : Occurrence) : Prop :=
  occurrence.before.getLast? = some occurrence.separator.character

end CWE.ParentPathSyntax
