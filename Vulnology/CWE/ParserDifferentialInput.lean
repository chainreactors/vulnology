import Vulnology.Theories.CheckedInput

/-! Host-approved component/parser bindings and security projections are
independent of the input to parse. Unknowns and duplicates are typed errors.
The ordered key/value format below is an executable instance, not a claim to
extract every external serialization or parser implementation. -/
namespace CWE.ParserDifferentialInput

abbrev Cell := Nat × Nat
abbrev Key := Nat × (Nat × Nat)
abbrev ParserKey := Nat × Nat

inductive Algorithm where
  | first | last | strict
  deriving DecidableEq

structure Descriptor where
  parser : ParserKey
  format : Nat
  algorithm : Algorithm
  deriving DecidableEq

structure Request where
  occurrence : Nat
  snapshot : Nat
  left : Nat
  right : Nat
  incarnation : Nat
  deriving DecidableEq

structure Environment where
  parsers : Option (List (Key × Option Descriptor))
  projections : Option (List ((Nat × Nat) × Option Nat))

inductive Failure where
  | unknownParsers | missingParser (component : Nat) | ambiguousParser (component : Nat)
  | unknownParser (component : Nat) | sameComponent | sameParser | differentFormats
  | unknownProjections | missingProjection | ambiguousProjection | unknownProjection
  | unknownInput | rejectedInput | securityDisagreement | abortedBeforeParsing | downstreamFailed
  deriving DecidableEq

structure Known where
  leftKey : Key
  rightKey : Key
  left : Descriptor
  right : Descriptor
  field : Nat
  input : List Cell
  deriving DecidableEq

def readParser (rows : List (Key × Option Descriptor)) (request : Request) (component : Nat) :
    Except Failure Descriptor := do
  let value ← CheckedInput.lookupUnique (.missingParser component) (.ambiguousParser component)
    (request.snapshot, component, request.incarnation) rows
  CheckedInput.require (.unknownParser component) value

def admit (environment : Environment) (input : Option (List Cell)) (request : Request) : Except Failure Known := do
  let rows ← CheckedInput.require .unknownParsers environment.parsers
  let left ← readParser rows request request.left
  let right ← readParser rows request request.right
  if request.left = request.right then throw .sameComponent
  if left.parser = right.parser then throw .sameParser
  if left.format ≠ right.format then throw .differentFormats
  let projections ← CheckedInput.require .unknownProjections environment.projections
  let observed ← CheckedInput.lookupUnique .missingProjection .ambiguousProjection
    (request.snapshot, left.format) projections
  let field ← CheckedInput.require .unknownProjection observed
  let source ← CheckedInput.require .unknownInput input
  pure ⟨(request.snapshot, request.left, request.incarnation),
    (request.snapshot, request.right, request.incarnation), left, right, field, source⟩

end CWE.ParserDifferentialInput
