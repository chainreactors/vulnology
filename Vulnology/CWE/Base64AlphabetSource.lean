import Vulnology.Theories.Material
import Vulnology.CWE.Base64Alphabet
import Vulnology.Theories.SourceByteSpan
import Vulnology.Theories.SourceDigest

namespace CWE.StandardCheck.Base64

structure Check where
  quantum : String
  alphabet : String
  decision : Bool
  deriving Lean.FromJson, BEq

structure Report where
  format : String
  source_sha256 : String
  python_sha256 : String
  quantum : String
  alphabet : String
  available : Bool
  checks : List Check
  admitted : Bool
  checkSite : Nat
  admitSite : Nat
  deriving Lean.FromJson

structure Policy where
  source_sha256 : String
  python_sha256 : String
  usage : String
  decisionRule : String
  quantum : String
  alphabet : String
  available : Bool
  required : Bool
  securityRelevant : Bool
  deriving Lean.FromJson

inductive Error where
  | wrongFormat | differentSource | differentInterpreter | differentScope | differentSite
  | differentInvocation | unsupportedQuantum | unsupportedAlphabet | differentCheck | differentDisposition
  deriving DecidableEq

private def basic := "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/"

private def inAlphabet (alphabet text : String) : Bool :=
  text.toList.all alphabet.toList.contains

def inspect (r : Report) (source revision : String) (p : Policy) : Except Error Observation := do
  if r.format != "witness-python-base64-alphabet/1" then throw .wrongFormat
  if !SourceDigest.isSha256 revision || p.source_sha256 != revision || r.source_sha256 != revision then
    throw .differentSource
  if !SourceDigest.isSha256 p.python_sha256 || r.python_sha256 != p.python_sha256 then throw .differentInterpreter
  if p.usage != "RFC 4648 sections 3.3 and 4 / basic unpadded quantum alphabet gate" ||
      p.decisionRule != "evaluate membership in Table 1 and accept exactly its members" then throw .differentScope
  if r.checkSite ≥ r.admitSite || !SourceByteSpan.identifier source r.checkSite "in_alphabet" ||
      !SourceByteSpan.identifier source r.admitSite "admit" then throw .differentSite
  if r.quantum != p.quantum || r.alphabet != p.alphabet || r.available != p.available then throw .differentInvocation
  if r.quantum.length != 4 || !r.quantum.toList.all (fun c => c.toNat < 128 && c != '=') then throw .unsupportedQuantum
  if r.alphabet.isEmpty || !(inAlphabet basic r.alphabet) || !r.alphabet.toList.Nodup then throw .unsupportedAlphabet
  let implemented := inAlphabet r.alphabet r.quantum
  let expectedChecks := if r.available then [Check.mk r.quantum r.alphabet implemented] else []
  if r.checks != expectedChecks then throw .differentCheck
  let decision := r.checks.head?.map Check.decision
  if r.admitted != (decision == some true) then throw .differentDisposition
  return ⟨p.required, p.securityRelevant, inAlphabet basic r.quantum, decision⟩

end CWE.StandardCheck.Base64
