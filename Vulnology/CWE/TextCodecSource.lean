import Vulnology.Theories.Material
import Vulnology.CWE.CWE838OutputContext
import Vulnology.Theories.SourceDigest
import Vulnology.Theories.SourceByteSpan

namespace CWE.TextCodec

structure Report where
  format : String
  source_sha256 : String
  python_sha256 : String
  input : String
  argument : String
  selected : String
  decoder_argument : String
  expected : String
  wire : String
  decoded : String
  encode_site : Nat
  decode_site : Nat
  deriving Lean.FromJson

structure Policy where
  source_sha256 : String
  python_sha256 : String
  decoder_argument : String
  expected : String
  deriving Lean.FromJson

inductive Error where
  | wrongFormat | differentSource | differentInterpreter | differentReceiver | wrongSite | unknownScheme
  deriving DecidableEq

def inspect (r : Report) (source revision : String) (p : Policy) : Except Error Report := do
  if r.format != "witness-python-text-codec/1" then throw .wrongFormat
  if !SourceDigest.isSha256 revision || p.source_sha256 != revision || r.source_sha256 != revision then
    throw .differentSource
  if !SourceDigest.isSha256 p.python_sha256 || r.python_sha256 != p.python_sha256 then throw .differentInterpreter
  if r.expected != p.expected || r.decoder_argument != p.decoder_argument then throw .differentReceiver
  if r.encode_site >= r.decode_site || !SourceByteSpan.identifier source r.encode_site "encode" ||
      !SourceByteSpan.identifier source r.decode_site "decode" then throw .wrongSite
  if r.selected.isEmpty || r.expected.isEmpty then throw .unknownScheme
  return r

/-- The context is the decoder site within this receipt. Its canonical codec
identity comes from the bound receiver configuration. The caller supplies
the required structure of a text message independently of its encoding. -/
abbrev Report.context {S : Type} (r : Report) (shape : String → S) : OutputEncodingContext String String String S Nat String where
  output := {
    flow := {
      inScope := (· = r.input)
      produced := fun i w => i = r.input ∧ w = r.wire
      interpret := fun w o => w = r.wire ∧ o = some r.decoded
      acceptable := fun i text => text = i }
    structureOf := Option.map shape
    intendedStructure := shape }
  selectedFor := fun i w c e => i = r.input ∧ w = r.wire ∧ c = r.decode_site ∧ e = r.selected
  accepts := fun c e => if c = r.decode_site then some (decide (e = r.expected)) else none

theorem mismatch_iff {S : Type} (r : Report) (shape : String → S) :
    InappropriateEncodingForOutputContext (r.context shape) r.input ↔ r.selected ≠ r.expected := by
  constructor
  · rintro ⟨_, _, _, _, _, ⟨_, _, rfl, rfl⟩, mismatch⟩
    simpa [Report.context] using mismatch
  · intro different
    exact ⟨rfl, r.wire, r.decode_site, r.selected, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩,
      by simp [Report.context, different]⟩

theorem same_text_preserves_shape {S : Type} (r : Report) (shape : String → S) (same : r.decoded = r.input) :
    ¬ ImproperOutputEncoding (r.context shape).output r.input := by
  rintro ⟨_, _, _, _, ⟨_, rfl⟩, changed⟩
  exact changed (congrArg (fun text => some (shape text)) same)

end CWE.TextCodec
