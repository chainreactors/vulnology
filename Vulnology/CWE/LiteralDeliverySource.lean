import Vulnology.Theories.Material
import Vulnology.CWE.LiteralDelivery
import Vulnology.Theories.SourceDigest
import Vulnology.Theories.SourceByteSpan

namespace CWE.LiteralDelivery.Source

structure Report where
  format : String
  source_sha256 : String
  python : String
  python_sha256 : String
  engine : String
  engine_sha256 : String
  sink : Sink
  entry : String
  entry_site : Nat
  callee : String
  call_site : Nat
  input : String
  wire : Frame
  decoded : Frame
  deriving Lean.FromJson

structure Policy where
  source_sha256 : String
  python_sha256 : String
  engine_sha256 : String
  sink : Sink
  entry : String
  callee : String
  input : String
  submittedControl : List String
  intendedControl : List String
  deriving Lean.FromJson

inductive Error where
  | wrongFormat | differentSource | differentEngine | differentSink
  | differentInvocation | wrongSite | wrongWire | missingControl
  deriving DecidableEq

/-- Reject mismatched bindings before using the receiver's evidence. A valid
receipt retains its actual decoded structure, including any disagreement with
the host's intended meaning. -/
def inspect (kind : Sink) (r : Report) (source revision : String) (p : Policy) :
    Except Error (Observation kind) := do
  if r.format != "witness-python-literal-delivery/1" then throw .wrongFormat
  if !SourceDigest.isSha256 revision || r.source_sha256 != revision || p.source_sha256 != revision then
    throw .differentSource
  if r.python.isEmpty || r.engine.isEmpty || !SourceDigest.isSha256 p.python_sha256 ||
      !SourceDigest.isSha256 p.engine_sha256 || r.python_sha256 != p.python_sha256 ||
      r.engine_sha256 != p.engine_sha256 then throw .differentEngine
  if p.sink != kind || r.sink != kind then throw .differentSink
  if r.entry != p.entry || r.callee != p.callee || r.input != p.input then throw .differentInvocation
  if r.entry_site >= r.call_site || !SourceByteSpan.identifier source r.entry_site p.entry ||
      !SourceByteSpan.identifier source r.call_site p.callee then throw .wrongSite
  if p.submittedControl.isEmpty || p.intendedControl.isEmpty || r.decoded.control.isEmpty then throw .missingControl
  if r.wire != ⟨p.submittedControl, [p.input]⟩ then throw .wrongWire
  return ⟨p.input, r.wire, r.decoded, ⟨p.intendedControl, [p.input]⟩⟩

end CWE.LiteralDelivery.Source
