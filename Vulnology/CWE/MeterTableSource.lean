import Vulnology.Theories.Material
import Vulnology.Theories.SourceByteSpan
import Vulnology.Theories.SourceDigest

namespace CWE.MeterTable

abbrev Entries := List (String × Nat)

structure Lookup where
  entries : Entries
  used : List Nat
  returned : List Nat
  deriving Lean.FromJson

structure Continuity where
  sameTable : Bool
  sameBank : Bool
  deriving Lean.FromJson

structure Report where
  format : String
  source_sha256 : String
  python_sha256 : String
  readings : List Nat
  first : Lookup
  second : Lookup
  name : String
  continuity : Option Continuity
  sampleSite : Nat
  selector : SourceByteSpan
  readSite : Nat
  deriving Lean.FromJson

structure Policy where
  source_sha256 : String
  python_sha256 : String
  readings : List Nat
  first : Entries
  second : Entries
  functionName : String
  name : String
  unique : Bool
  fixedForObject : Bool
  intended : List Nat
  deriving Lean.FromJson

inductive Error where
  | wrongFormat | differentSource | differentInterpreter | differentSelector | wrongSite
  | differentBank | differentTable | invalidSlot | differentUses | differentReadings
  | invalidIntent | missingHistory | differentHistory | unresolvedReference | ambiguousResolution
  deriving DecidableEq

private def checkLookup (r : Lookup) (entries : Entries) (bank : List Nat) (name : String) : Except Error Unit := do
  if r.entries != entries || entries.length > 32 then throw .differentTable
  if !entries.all (fun (key, slot) => !key.isEmpty && slot < bank.length) then throw .invalidSlot
  let targets := (entries.filter (fun row => row.1 == name)).map Prod.snd
  if r.used != targets then throw .differentUses
  let some values := r.used.mapM (fun slot => bank[slot]?) | throw .invalidSlot
  if r.returned != values then throw .differentReadings

def inspect (r : Report) (source revision : String) (p : Policy) : Except Error Unit := do
  match r.format with
  | "witness-python-meter-table/1" => if r.continuity.isSome then throw .wrongFormat
  | "witness-python-meter-table/2" => if r.continuity.isNone then throw .missingHistory
  | _ => throw .wrongFormat
  if !SourceDigest.isSha256 revision || p.source_sha256 != revision || r.source_sha256 != revision then
    throw .differentSource
  if !SourceDigest.isSha256 p.python_sha256 || r.python_sha256 != p.python_sha256 then throw .differentInterpreter
  if r.name != p.name || r.name.isEmpty then throw .differentSelector
  let literal := r.selector.read source
  if r.sampleSite >= r.selector.start_byte || r.selector.end_byte > r.readSite ||
      !SourceByteSpan.identifier source r.sampleSite p.functionName || !SourceByteSpan.identifier source r.readSite "read" ||
      (literal != some ("\"" ++ r.name ++ "\"") && literal != some ("'" ++ r.name ++ "'")) then throw .wrongSite
  if r.readings != p.readings || r.readings.length > 32 || !r.readings.all (· < 256) then throw .differentBank
  if !p.intended.all (· < r.readings.length) || !decide p.intended.Nodup then throw .invalidIntent
  checkLookup r.first p.first r.readings r.name
  checkLookup r.second p.second r.readings r.name

end CWE.MeterTable
