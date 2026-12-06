import Vulnology.Theories.Material
import Vulnology.CWE.CWE1069EmptyExceptionBlock
import Vulnology.Theories.SourceBodyTokens

namespace CWE.EmptyExceptionBlock.Source

structure Input where
  revision : String
  callable : String
  text : String

structure Body where
  start_byte : Nat
  end_byte : Nat
  deriving Lean.FromJson

structure Handler extends Body where
  site : Nat
  tokens : List SourceBodyTokens.Occurrence
  deriving Lean.FromJson

structure Report where
  format : String
  language : String
  source_sha256 : String
  function : String
  body : Body
  handlers : List Handler
  deriving Lean.FromJson

inductive Error where
  | wrongFormat (found : String)
  | unsupportedLanguage (found : String)
  | wrongRevision (found : String)
  | wrongCallable (found : String)
  | invalidCallableBody (error : SourceBodyTokens.Error)
  | invalidHandlerSite (site : Nat)
  | invalidHandlerBody (site : Nat) (error : SourceBodyTokens.Error)
  deriving DecidableEq

private def inventory (report : Report) (body : Body) (tokens : List SourceBodyTokens.Occurrence) :
    SourceBodyTokens.Inventory :=
  ⟨"witness-halstead-source/1", report.language, report.source_sha256, report.function,
    body.start_byte, body.end_byte, tokens⟩

def Report.read (report : Report) (input : Input) :
    Except Error (List (ExceptionHandling.Block String Nat)) := do
  if report.format != "witness-exception-blocks-source/1" then throw (.wrongFormat report.format)
  if report.language != "typescript" then throw (.unsupportedLanguage report.language)
  if report.source_sha256 != input.revision then throw (.wrongRevision report.source_sha256)
  if report.function != input.callable then throw (.wrongCallable report.function)
  let _ ← ((inventory report report.body []).read input.text false).mapError Error.invalidCallableBody
  let mut previous := report.body.start_byte - 1
  let mut blocks := []
  for handler in report.handlers do
    let failure := Error.invalidHandlerSite handler.site
    if !(previous < handler.site && handler.site + 5 < handler.start_byte &&
        handler.start_byte ≤ handler.end_byte && handler.end_byte < report.body.end_byte) then throw failure
    let (_, keyword) ← CheckedInput.require failure (SourceByteCursor.advance false input.text.toList handler.site [])
    if keyword.take 5 != "catch".toList then throw failure
    let tokens ← ((inventory report handler.toBody handler.tokens).read input.text false).mapError (Error.invalidHandlerBody handler.site)
    -- An explicit empty statement has no code. All other lexical tokens do.
    let contents := tokens.map fun token => token.token.spelling != ";"
    blocks := ⟨input.callable, handler.site, some contents⟩ :: blocks
    previous := handler.site
  return blocks.reverse

def verdict (report : Report) (input : Input) : Except Error Bool := do
  return decide (CWE.EmptyExceptionBlock input.callable (← report.read input))

end CWE.EmptyExceptionBlock.Source
