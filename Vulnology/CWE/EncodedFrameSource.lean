import Vulnology.Theories.Material
import Vulnology.CWE.EncodedInputSource

namespace CWE.EncodedInput.Frame

open Source

structure Sites where
  first : Nat
  second : Nat
  deriving DecidableEq, Lean.FromJson

structure Rejection where
  codec : String
  start : Nat
  «end» : Nat
  reason : String
  deriving DecidableEq, Lean.FromJson

structure Report where
  format : String
  source_sha256 : String
  python_sha256 : String
  secondDecoder : String
  normalized : Bool
  sites : Sites
  parts : List Part
  wire : List Nat
  boundary : Nat
  value : Option String
  rejection : Option Rejection
  unicodeVersion : String
  deriving Lean.FromJson

structure Review extends Policy where
  unicodeVersion : String
  deriving Lean.FromJson

/-- NFC for the small published alphabet accepted by this inspector. Unhandled
combining sequences are explicit inspection failures. -/
private def composed : List Char → Option (List Char)
  | 'e' :: '\u0301' :: rest => (composed rest).map ('é' :: ·)
  | c :: rest => if c.toNat < 128 || c = 'é' || c = '色' then (composed rest).map (c :: ·) else none
  | [] => some []

private def layout (r : Report) (src : String) : Except Error Unit := do
  let word ← match r.secondDecoder with
    | "right" | "left" => pure r.secondDecoder
    | "ascii" => pure "\"ascii\""
    | _ => throw .codecIdentity
  let head := "def receive(wire, boundary, left, right, normalize):\n    head = wire[:boundary]."
  let tail := head ++ "decode(left)\n    tail = wire[boundary:]."
  let finish := if r.normalized then "normalize(\"NFC\", head + tail)" else "head + tail"
  if src != tail ++ "decode(" ++ word ++ ")\n    return " ++ finish ++ "\n" then throw .differentSource
  if r.sites != ⟨head.utf8ByteSize,tail.utf8ByteSize⟩ then throw .differentSites

private def read (r : Report) (src sr : String) (a : Review) : Except Error Contents := do
  if r.format != "witness-python-framed-codec/1" then throw .wrongFormat
  if r.source_sha256 != sr then throw .differentSource
  if !SourceDigest.isSha256 r.python_sha256 || a.pythonRevision != r.python_sha256 then throw .differentRuntime
  if a.unicodeVersion.isEmpty || r.unicodeVersion != a.unicodeVersion then throw .unknownNormalization
  layout r src
  let [left,right] := r.parts | throw .differentFragments
  if left.text.isEmpty || right.text.isEmpty then throw .differentFragments
  let l ← left.check
  let h ← right.check
  if r.boundary != left.bytes.length || r.wire != left.bytes ++ right.bytes then throw .differentBoundary
  let target ← match r.secondDecoder with
    | "left" => pure l | "right" => pure h | "ascii" => pure Scheme.ascii | _ => throw .codecIdentity
  match ← decoded right h target with
  | none =>
    let pos ← CheckedInput.require .differentRejection (right.bytes.findIdx? (· ≥ 128))
    if r.rejection != some ⟨"ascii",pos,pos+1,"ordinal not in range(128)"⟩ then throw .differentRejection
    if r.value.isSome then throw .differentOutput
  | some tail =>
    let text := left.text ++ tail
    let result ← if r.normalized then
      CheckedInput.require .unknownNormalization ((composed text.toList).map String.mk)
      else pure text
    if r.rejection.isSome then throw .differentRejection
    if r.value != some result then throw .differentOutput
  return ⟨[l,h],left.text ++ right.text,r.value⟩

def alternateRule := rule .alternate Review.toPolicy read
def mixedRule := rule .mixed Review.toPolicy read
def unicodeRule := rule .unicode Review.toPolicy read

end CWE.EncodedInput.Frame
