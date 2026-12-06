import Vulnology.Theories.Material
import Vulnology.CWE.NullTermination
import Vulnology.CWE.SentinelEdit
import Vulnology.Theories.SourceDigest
import Vulnology.Theories.SourceByteSpan

namespace CWE.ArraySentinel

structure Report where
  format : String
  source_sha256 : String
  python_sha256 : String
  before : List Nat
  position : Nat
  octet : Nat
  after : List Nat
  firstTerminator : Int
  writeSite : Nat
  consumerSite : Nat
  deriving Lean.FromJson

structure Policy where
  source_sha256 : String
  python_sha256 : String
  before : List Nat
  position : Nat
  octet : Nat
  markerSlots : List Nat
  preserveSentinels : Bool
  forbidNewSentinels : Bool
  mustTerminate : Bool
  intendedLength : Nat
  deriving Lean.FromJson

inductive Error where
  | wrongFormat | differentSource | differentInterpreter | wrongSite | differentWrite | invalidOctets
  | differentResult | differentConsumer | invalidMarkerSlots
  deriving DecidableEq

def endPosition (block : List Nat) : Option Nat := block.findIdx? (· == 0)

def inspect (r : Report) (source revision : String) (p : Policy) : Except Error Unit := do
  if r.format != "witness-python-array-sentinels/1" then throw .wrongFormat
  if !SourceDigest.isSha256 revision || p.source_sha256 != revision || r.source_sha256 != revision then
    throw .differentSource
  if !SourceDigest.isSha256 p.python_sha256 || r.python_sha256 != p.python_sha256 then throw .differentInterpreter
  if r.writeSite >= r.consumerSite || !SourceByteSpan.identifier source r.writeSite "replace" ||
      !SourceByteSpan.identifier source r.consumerSite "terminated_length" then throw .wrongSite
  if r.before != p.before || r.position != p.position || r.octet != p.octet then throw .differentWrite
  if r.position >= r.before.length || r.before.length > 64 || r.octet > 255 ||
      !r.before.all (· < 256) then throw .invalidOctets
  if p.markerSlots.length > r.before.length || !p.markerSlots.all (· < r.before.length) ||
      !decide p.markerSlots.Nodup then throw .invalidMarkerSlots
  if r.after != r.before.set r.position r.octet then throw .differentResult
  let observed := match endPosition r.after with
    | none => (-1 : Int)
    | some n => Int.ofNat n
  if r.firstTerminator != observed then throw .differentConsumer
  return ()

end CWE.ArraySentinel
