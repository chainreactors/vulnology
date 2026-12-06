import Vulnology.Theories.Material
import Vulnology.Theories.SourceDigest
import Vulnology.Theories.SourceByteSpan

namespace CWE.RecordIntegrity

structure Comparison where
  computed : Nat
  supplied : Nat
  deriving Lean.FromJson, BEq

structure Trial where
  sent : List Nat
  received : List Nat
  comparisons : List Comparison
  delivered : Option Nat

/-- A missing result and an explicit JSON null (receiver rejected the frame)
are distinct. The standard optional-field decoder accepts either as none. -/
instance : Lean.FromJson Trial where
  fromJson? j := do
    let field := fun (key : String) => j.getObjVal? key
    return ⟨← Lean.fromJson? (← field "sent"), ← Lean.fromJson? (← field "received"),
      ← Lean.fromJson? (← field "comparisons"), ← Lean.fromJson? (← field "delivered")⟩

structure Report where
  format : String
  source_sha256 : String
  python_sha256 : String
  grammar : String
  validation : Bool
  original : Nat
  alternate : Nat
  emitted : List Nat
  trials : List Trial
  layoutSite : Nat
  encodeSite : Nat
  receiveSite : Nat
  deriving Lean.FromJson

structure Policy where
  source_sha256 : String
  python_sha256 : String
  grammar : String
  validation : Bool
  original : Nat
  alternate : Nat
  requiresValueCheck : Bool
  deliveryScope : String
  deriving Lean.FromJson

inductive Error where
  | wrongFormat | differentSource | differentInterpreter | wrongSite | differentInvocation
  | unknownGrammar | unknownScope | wrongEmission | incompleteTrials | differentDatagram
  | differentComparison | differentDisposition
  deriving DecidableEq

/-- Reflected IEEE CRC-32 of one octet, with all-ones initial and final XOR. -/
def crc32 (octet : Nat) : Nat :=
  let step := fun (word : Nat) =>
    if word % 2 = 1 then (word >>> 1) ^^^ 0xEDB88320 else word >>> 1
  Nat.rec (0xFFFFFFFF ^^^ octet) (fun _ word => step word) 8 ^^^ 0xFFFFFFFF

private def frame (reading : Nat) : Option Nat → List Nat
  | none => [reading]
  | some c => [reading, c / 0x1000000, c / 0x10000 % 256, c / 256 % 256, c % 256]

structure Delivery where
  reading : Nat
  decision : Option Bool
  delivered : Option Nat
  deriving DecidableEq

structure Observation where
  field : Option Nat
  requiresValueCheck : Bool
  original : Delivery
  alternate : Delivery
  deriving DecidableEq

private def inspectTrial (trial : Trial) (reading : Nat) (field : Option Nat) (validate : Bool) :
    Except Error Delivery := do
  if trial.sent != frame reading field || trial.received != trial.sent then throw .differentDatagram
  let expected := if validate then field.map (Comparison.mk (crc32 reading)) else none
  if trial.comparisons != expected.toList then throw .differentComparison
  let decision := trial.comparisons.head?.map (fun c => c.computed == c.supplied)
  if trial.delivered != (if decision == some false then none else some reading) then throw .differentDisposition
  return ⟨reading, decision, trial.delivered⟩

def inspect (r : Report) (source revision : String) (p : Policy) : Except Error Observation := do
  if r.format != "witness-python-record-integrity/1" then throw .wrongFormat
  if !SourceDigest.isSha256 revision || p.source_sha256 != revision || r.source_sha256 != revision then
    throw .differentSource
  if !SourceDigest.isSha256 p.python_sha256 || p.python_sha256 != r.python_sha256 then throw .differentInterpreter
  if !(r.layoutSite < r.encodeSite && r.encodeSite < r.receiveSite) ||
      !SourceByteSpan.identifier source r.layoutSite "layout" ||
      !SourceByteSpan.identifier source r.encodeSite "encode" ||
      !SourceByteSpan.identifier source r.receiveSite "receive" then throw .wrongSite
  if r.grammar != p.grammar || r.validation != p.validation || r.original != p.original ||
      r.alternate != p.alternate || r.original == r.alternate || r.original > 255 || r.alternate > 255 then
    throw .differentInvocation
  if p.deliveryScope != "original-or-one-octet-substitution-preserving-field" then throw .unknownScope
  let field ← match p.grammar with
    | "!B" => pure none
    | "!BI" => pure (some (crc32 r.original))
    | _ => throw .unknownGrammar
  if r.emitted != frame r.original field then throw .wrongEmission
  let [first, second] := r.trials | throw .incompleteTrials
  let original ← inspectTrial first r.original field r.validation
  let alternate ← inspectTrial second r.alternate field r.validation
  return ⟨field, p.requiresValueCheck, original, alternate⟩

end CWE.RecordIntegrity
