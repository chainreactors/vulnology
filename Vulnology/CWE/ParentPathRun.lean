import Vulnology.CWE.DirectoryParentPaths
import Vulnology.Theories.DataTransform
import Vulnology.CWE.PathRequestContext

/-! Original consecutive parent components retain individual positions, even
when earlier components are removed during path construction. -/
namespace CWE.ParentPathSyntax

def parentStep (separator : Separator) : List Char := ['.', '.', separator.character]

def parents (separator : Separator) : Nat → List Char
  | 0 => []
  | count + 1 => parents separator count ++ parentStep separator

theorem parents_add (separator : Separator) (first second : Nat) :
    parents separator (first + second) = parents separator first ++ parents separator second := by
  induction second with
  | zero => simp [parents]
  | succ second ih => simp [parents, ih, List.append_assoc]

theorem parents_split (separator : Separator) {count index : Nat} (within : index < count) :
    parents separator count = parents separator index ++ parentStep separator ++
      parents separator (count - (index + 1)) := by
  have countEqual : count = index + 1 + (count - (index + 1)) := by omega
  calc
    parents separator count = parents separator (index + 1 + (count - (index + 1))) :=
      congrArg (parents separator) countEqual
    _ = _ := by rw [parents_add]; rfl

structure Run where
  before : List Char
  directory : List Char
  separator : Separator
  count : Nat
  after : List Char
  deriving DecidableEq, BEq

def Run.head (run : Run) : List Char := run.before ++ run.directory ++ [run.separator.character]

def Run.render (run : Run) : String :=
  String.mk (run.head ++ parents run.separator run.count ++ run.after)

def Run.occurrence (run : Run) (index : Nat) : Occurrence :=
  ⟨run.head ++ parents run.separator index, run.separator,
    parents run.separator (run.count - (index + 1)) ++ run.after⟩

theorem Run.occurrence_render {run : Run} {index : Nat} (within : index < run.count) :
    (run.occurrence index).render = run.render := by
  change String.mk ((run.head ++ parents run.separator index) ++ parentStep run.separator ++
    (parents run.separator (run.count - (index + 1)) ++ run.after)) = _
  unfold Run.render
  rw [parents_split run.separator within]
  simp only [List.append_assoc]

theorem Run.occurrence_preceded (run : Run) (index : Nat) : (run.occurrence index).Preceded := by
  unfold Occurrence.Preceded Run.occurrence
  cases index with
  | zero =>
    simp only [parents, List.append_nil, Run.head]
    exact List.getLast?_concat
  | succ index =>
    simp [parents, parentStep]

end CWE.ParentPathSyntax
