import Vulnology.Theories.Material
import Vulnology.Theories.CheckedInput
import Vulnology.Theories.SourceByteSpan

namespace ConstantReturnSource

abbrev Span := SourceByteSpan

structure Report where
  format : String
  language : String
  source_sha256 : String
  function : String
  declaration : Span
  deriving Lean.FromJson

inductive Error where
  | wrongFormat (found : String)
  | wrongScope (language callable : String)
  | wrongRevision (found : String)
  | invalidDeclarationSpan (start stop : Nat)
  | unsupportedDeclaration (site : Nat)
  deriving DecidableEq

def horizontal (c : Char) : Bool := c == ' ' || c == '\t' || c == '\r'

private def whitespace (c : Char) : Bool := horizontal c || c == '\n'

def consume (literal : String) (source : List Char) : Option (List Char) :=
  if source.take literal.length == literal.toList then some (source.drop literal.length) else none

private def literalChar (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || ('0' ≤ c && c ≤ '9') || c ∈ [' ', '_', '-', '.']

def quoted (input : List Char) : Option (String × List Char) := do
  let contents ← consume "\"" input
  let value := contents.takeWhile literalChar
  let rest ← consume "\"" (contents.drop value.length)
  return (String.mk value, rest)

/-- The entire admitted declaration returns one literal without evaluating
external code. A newline after `return` is not horizontal whitespace. -/
private def constantReturn (language callable : String) (declaration : List Char) : Option String := do
  let (keyword, separator) ← match language with
    | "go" => some ("func", "")
    | "typescript" => some ("function", ":")
    | _ => none
  let header ← consume (keyword ++ " " ++ callable ++ "()") declaration
  let result ← consume separator (header.dropWhile horizontal)
  let rest ← consume "string" (result.dropWhile horizontal)
  let body ← consume "{" (rest.dropWhile horizontal)
  let expression ← consume "return" (body.dropWhile whitespace)
  let (value, tail) ← quoted (expression.dropWhile horizontal)
  let close := tail.dropWhile whitespace
  let close := if close.head? == some ';' then close.drop 1 |>.dropWhile whitespace else close
  if close == ['}'] then some value else none

def read (language callable text : String) (span : Span) : Except Error String := do
  let start := span.start_byte
  let stop := span.end_byte
  let failure := Error.invalidDeclarationSpan start stop
  if start >= stop then throw failure
  let declaration ← CheckedInput.require failure (span.read text)
  CheckedInput.require (.unsupportedDeclaration start) (constantReturn language callable declaration.toList)

def Report.observe (report : Report) (language revision callable text : String) : Except Error String := do
  if report.format != "witness-constant-return-source/1" then throw (.wrongFormat report.format)
  if (language != "go" && language != "typescript") || report.language != language || report.function != callable then
    throw (.wrongScope report.language report.function)
  if report.source_sha256 != revision then throw (.wrongRevision report.source_sha256)
  read language callable text report.declaration

end ConstantReturnSource
