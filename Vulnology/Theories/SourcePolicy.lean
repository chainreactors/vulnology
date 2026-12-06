import Vulnology.Theories.Material
import Vulnology.Theories.CheckedInput
import Vulnology.Theories.SourcePhysicalLines

namespace SourcePolicy

structure Scope where
  language : String
  revision : String
  callable : String
  deriving DecidableEq, Lean.FromJson

/-- Exact source use and occurrence shared by executable source assessments.
This identifies the requested observation; it supplies no execution evidence. -/
structure Invocation extends Scope where
  source : String
  usage : String
  occurrence : Nat

inductive Error where
  | invalidDocument
  | wrongScope
  | documentText (error : SourcePhysicalLines.Error)
  deriving DecidableEq

/-- One independently approved assertion about an exact callable and revision.
The caller interprets the assertion; this layer validates only its scope. -/
def assertion (scope : Scope) (header document : String) : Except Error (List Char) := do
  let lines ← (SourcePhysicalLines.physicalLines document).mapError Error.documentText
  if lines.length != 5 || lines.head? != some header.toList then throw .invalidDocument
  if lines[1]? != some ("language: " ++ scope.language).toList ||
      lines[2]? != some ("source-sha256: " ++ scope.revision).toList ||
      lines[3]? != some ("callable: " ++ scope.callable).toList then throw .wrongScope
  CheckedInput.require .invalidDocument lines[4]?

inductive BooleanError where
  | document (error : Error)
  | unknownAssertion
  | invalidAssertion
  deriving DecidableEq

/-- Unknown and malformed assertions are explicit errors, distinct from an
independently approved negative assertion. -/
def booleanAssertion (scope : Scope) (header key document : String) : Except BooleanError Bool := do
  let line ← (assertion scope header document).mapError BooleanError.document
  let value := String.mk line
  if value == key ++ ": yes" then return true
  if value == key ++ ": no" then return false
  if value == key ++ ": unknown" then throw .unknownAssertion
  throw .invalidAssertion

end SourcePolicy
