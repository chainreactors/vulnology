import Vulnology.Theories.Material
import Vulnology.Theories.CheckedInput
import Vulnology.Theories.SourceBodyToken
import Vulnology.Theories.SourceByteCursor

namespace SourceBodyTokens

structure Occurrence where
  start_byte : Nat
  end_byte : Nat
  role : String
  deriving Lean.FromJson

structure Inventory where
  format : String
  language : String
  source_sha256 : String
  function : String
  start_byte : Nat
  end_byte : Nat
  tokens : List Occurrence
  deriving Lean.FromJson

inductive Error where
  | invalidScope
  | invalidSpan (start stop : Nat)
  | invalidSpelling (start stop : Nat)
  | unknownRole (role : String)
  deriving DecidableEq

/-- `afterLineBreak` records line breaks between tokens. Some languages,
including Go and TypeScript, give meaning to a token's position on a new line. -/
structure LocatedToken where
  token : Token
  afterLineBreak : Bool
  deriving DecidableEq

/-- Read report spans in a single pass over the original text. Counting bytes
per character rejects offsets that split a UTF-8 character. The approved
parser owns scope selection, completeness and token classification. -/
def Inventory.read (inventory : Inventory) (source : String) (trackLineBreaks : Bool) : Except Error (List LocatedToken) := do
  if inventory.start_byte == 0 || inventory.start_byte > inventory.end_byte then throw .invalidScope
  let (_, afterPrefix) ← CheckedInput.require .invalidScope (SourceByteCursor.advance false source.toList (inventory.start_byte - 1) [])
  let '{' :: body := afterPrefix | throw .invalidScope
  let (previous, remaining, reversed) ← inventory.tokens.foldlM (fun (previous, remaining, tokens) occurrence => do
    let start := occurrence.start_byte
    let stop := occurrence.end_byte
    if previous > start || start >= stop || stop > inventory.end_byte then
      throw (.invalidSpan start stop)
    let failure := Error.invalidSpelling start stop
    let (gap, skipped) ← CheckedInput.require failure (SourceByteCursor.advance trackLineBreaks remaining (start - previous) [])
    let (spelling, remaining) ← CheckedInput.require failure (SourceByteCursor.advance true skipped (stop - start) [])
    let role ← match occurrence.role with
      | "operator" => pure Role.operator
      | "operand" => pure Role.operand
      | unknown => throw (.unknownRole unknown)
    let brokeLine := gap.any fun c => c == '\n' || c == '\r' || c == '\u2028' || c == '\u2029'
    return (stop, remaining, ⟨⟨role, String.mk spelling⟩, brokeLine⟩ :: tokens)) (inventory.start_byte, body, [])
  let (_, suffix) ← CheckedInput.require .invalidScope (SourceByteCursor.advance false remaining (inventory.end_byte - previous) [])
  let '}' :: _ := suffix | throw .invalidScope
  return reversed.reverse

def Inventory.bind (inventory : Inventory) (source : String) : Except Error (List Token) := do
  return (← inventory.read source false).map LocatedToken.token

end SourceBodyTokens
