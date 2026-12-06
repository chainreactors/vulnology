import Vulnology.Mod.SourceConventions
import Vulnology.Theories.SourcePhysicalLines
import Vulnology.Theories.CheckedInput

namespace CWE.Conventions.Text

structure File where
  scope : String
  bytes : String

abbrev Error := SourcePhysicalLines.Error
abbrev Line := SourcePhysicalLines.Line
abbrev horizontalSpace := SourcePhysicalLines.horizontalSpace

def physicalLines (file : File) : Except Error (List Line) := SourcePhysicalLines.physicalLines file.bytes

inductive Requirement where
  | indentation (allowed : Char)
  | noTrailingSpace
  | standardPrologue (lines : List Line)

def Requirement.facet : Requirement → Facet
  | .indentation _ => .indentation
  | .noTrailingSpace => .whitespace
  | .standardPrologue _ => .prologue

private def matchingLines (lines : List Line) (select : Line → Bool) : List Nat :=
  lines.zipIdx 1 |>.filterMap fun (line, number) => if select line then some number else none

def Requirement.inspect (requirement : Requirement) (file : File) : Except Error (List Nat) := do
  let lines ← physicalLines file
  match requirement with
  | .indentation allowed =>
      return matchingLines lines fun line =>
        !(line.all horizontalSpace) && (line.takeWhile horizontalSpace).any (· != allowed)
  | .noTrailingSpace =>
      return matchingLines lines fun line => line.getLast?.any horizontalSpace
  | .standardPrologue header =>
      return if lines.take header.length == header then [] else [1]

def Requirement.rule (requirement : Requirement) (id scope : String) : Rule File Nat Error :=
  ⟨id, requirement.facet, (·.scope == scope), requirement.inspect⟩

end CWE.Conventions.Text
