import Vulnology.Theories.Material
import Vulnology.CWE.EncodedInputSource
import Vulnology.CWE.TextCodecSource

namespace CWE.EncodedInput.Single

open Source

structure Review extends Policy where
  decoder : TextCodec.Policy
  deriving Lean.FromJson

private def hex (raw : List Nat) : String := String.mk (raw.flatMap fun n =>
  let digits := Nat.toDigitsCore 16 2 n []
  List.replicate (2 - digits.length) '0' ++ digits)

private def read (r : TextCodec.Report) (src sr : String) (a : Review) : Except Error Contents := do
  if r.python_sha256 != a.pythonRevision then throw .differentRuntime
  let _ ← (TextCodec.inspect r src sr a.decoder).mapError fun reason => match reason with
    | .differentInterpreter => .differentRuntime
    | .wrongSite => .differentSites
    | .unknownScheme => .codecIdentity
    | .differentReceiver => .differentReceiver
    | .wrongFormat => .wrongFormat
    | .differentSource => .differentSource
  let sent ← scheme r.argument
  let receiving ← scheme r.decoder_argument
  if canonical sent != r.selected || canonical receiving != r.expected then throw .codecIdentity
  let bytes ← encoded sent r.input
  if hex bytes != r.wire then throw .differentBytes
  let p : Part := ⟨r.input,r.argument,r.selected,bytes⟩
  if (← decoded p sent receiving) != some r.decoded then throw .differentOutput
  return ⟨[sent],r.input,some r.decoded⟩

def alternateRule := rule .alternate Review.toPolicy read
def unicodeRule := rule .unicode Review.toPolicy read

end CWE.EncodedInput.Single
