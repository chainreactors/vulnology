import Vulnology.Theories.Material
import Vulnology.CWE.RsaPadding
import Vulnology.Theories.SourcePolicy
import Vulnology.Theories.SourceDigest
import Vulnology.Theories.SourceByteSpan
import Vulnology.Theories.CheckedInput
import Vulnology.Theories.SourceInspectionRule

namespace CWE.RSAPadding.Edition

structure Sites where
  «seal» : Nat
  verify : Nat
  preview : Nat
  deriving Lean.FromJson

structure Event where
  action : String
  keyDigest : String
  inputBytes : Nat
  outputBytes : Nat
  deriving Lean.FromJson, DecidableEq, BEq

structure Report where
  format : String
  sourceRevision : String
  entry : String
  bindings : Sites
  go_sha256 : String
  examplesRevision : String
  go : String
  events : List Event
  deriving Lean.FromJson

structure Examples where
  encryptionModulus : String
  signatureModulus : String
  exponent : Nat
  signingInput : String
  signature : String
  deriving Lean.FromJson

structure OAEPParameters where
  hash : String
  mask : String
  label : String
  deriving Lean.FromJson, DecidableEq, BEq

structure ParameterReview where
  hash : Option String
  mask : Option String
  label : Option String
  deriving Lean.FromJson

inductive Parameters where | encryption (p : OAEPParameters) | pss384
  deriving DecidableEq

structure Policy where
  scope : SourcePolicy.Scope
  reportRevision : String
  examplesRevision : String
  goVersion : String
  goRevision : String
  index : Nat
  action : String
  encryptionParameters : Option ParameterReview
  encryptionKey : String
  verificationKey : String
  deriving Lean.FromJson

structure Material where
  report : Report
  examples : Examples
  examplesRevision : String

inductive Error where
  | differentSource | differentReport | differentScope | differentExamples | differentCompiler
  | differentSites | incompleteExecution | differentAction | missingParameters | differentParameters
  deriving DecidableEq

abbrev Evidence := CryptographicMethod.Use (Method Parameters) Empty Unit

private def atSite (source : String) (pos : Nat) (code : String) :=
  (SourceByteSpan.mk pos (pos + code.utf8ByteSize)).read source == some code

def inspect (m : Material) (source sr rr : String) (p : Policy) : Except Error Evidence := do
  let r := m.report
  if !SourceDigest.isSha256 sr || r.sourceRevision != sr || p.scope.revision != sr then throw .differentSource
  if !SourceDigest.isSha256 rr || p.reportRevision != rr || r.format != "witness-go-edition-rsa/1" then throw .differentReport
  if p.scope.language != "go" || p.scope.callable != r.entry || r.entry != "ApplyEditionRSA" then throw .differentScope
  if !SourceDigest.isSha256 p.goRevision || r.go_sha256 != p.goRevision || r.go != p.goVersion ||
      p.goVersion.isEmpty then throw .differentCompiler
  let ex := m.examples
  if !SourceDigest.isSha256 m.examplesRevision || r.examplesRevision != m.examplesRevision ||
      p.examplesRevision != m.examplesRevision || ex.exponent != 65537 || ex.encryptionModulus.length != 342 ||
      ex.signatureModulus.length != 342 || ex.encryptionModulus == ex.signatureModulus || ex.signature.length != 342 ||
      !SourceDigest.isSha256 p.encryptionKey || !SourceDigest.isSha256 p.verificationKey ||
      p.encryptionKey == p.verificationKey then throw .differentExamples
  if !atSite source r.bindings.«seal» "rsa.EncryptOAEP(sha256.New(), rand.Reader, key, message, []byte(\"edition\"))" ||
      !atSite source r.bindings.verify "rsa.VerifyPSS(key, crypto.SHA384, digest[:], signature, &rsa.PSSOptions{SaltLength: rsa.PSSSaltLengthEqualsHash})" ||
      !atSite source r.bindings.preview "case \"preview\":\n\t\treturn nil, nil" then throw .differentSites
  let expected : List Event := [⟨"seal", p.encryptionKey, 14, 256⟩,
    ⟨"verify", p.verificationKey, ex.signingInput.utf8ByteSize, 0⟩, ⟨"preview", "", 13, 0⟩]
  if r.events != expected then throw .incompleteExecution
  let event ← CheckedInput.require .incompleteExecution r.events[p.index]?
  if event.action != p.action then throw .differentAction
  match event.action with
  | "seal" =>
    let reviewed ← CheckedInput.require .missingParameters p.encryptionParameters
    let complete := CheckedInput.require .missingParameters (Value := String)
    let parameters : OAEPParameters := ⟨← complete reviewed.hash, ← complete reviewed.mask, ← complete reviewed.label⟩
    if parameters != ⟨"SHA-256","MGF1-SHA-256","edition"⟩ then throw .differentParameters
    return ⟨some (.algorithm (.rsaEncryption (.oaep (.encryption parameters)))), [()]⟩
  | "verify" => return ⟨some (.algorithm (.signature .pss384)), [()]⟩
  | "preview" => return ⟨none, []⟩
  | _ => throw .differentAction

def rule : SourceInspection.Rule Material Policy Error Evidence where
  inspect := inspect
  meaning := UseOfRSAAlgorithmWithoutOAEP
  decideMeaning _ := inferInstance

end CWE.RSAPadding.Edition
