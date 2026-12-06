import Vulnology.Theories.Material
import Vulnology.CWE.ProtectedInputIntegrity
import Vulnology.CWE.EditionPublication
import Vulnology.Theories.SourceInspectionRule

namespace CWE.ProtectedInput.Edition
open EditionSubmission

structure Transfer where
  packetBytes : Nat
  opened : String
  deriving Lean.FromJson

structure Report extends Receipt where
  decoderRevision : String
  suite : String
  provider : String
  providerVersion : String
  providerRevision : String
  transfers : List Transfer
  deriving Lean.FromJson

structure Project where
  receipt : Report
  decoder : String
  decoderRevision : String

structure Policy extends Review where
  decoderRevision : String
  suite : String
  providerVersion : String
  providerRevision : String
  pythonRevision : String
  reliesOnProtection : Option Bool
  issuerKeyProtected : Option Bool
  issuedReferenceTrusted : Option Bool
  otherCoveringControls : Option (List String)
  deriving Lean.FromJson

inductive Error where
  | edition (reason : EditionSubmission.Error) | differentDecoder | unknownSuite | differentProvider
  | differentDelivery | unknownControls | unknownDuty (name : String)
  deriving DecidableEq

private def rot13 := "def unwrap(packet, codec):\n    return codec.decode(packet.decode(\"ascii\"), \"rot_13\").encode(\"ascii\")\n"
private def ctr := "def unwrap(packet, key, nonce, cipher, aes, ctr):\n    reader = cipher(aes(key), ctr(nonce)).decryptor()\n    return reader.update(packet) + reader.finalize()\n"
private def gcm := "def unwrap(packet, key, nonce, aesgcm):\n    return aesgcm(key).decrypt(nonce, packet, None)\n"

structure Decoder where
  representation : Representation
  authenticated : Bool
  tagBytes : Nat

private def decoder (p : Project) (a : Policy) : Except Error Decoder := do
  let r := p.receipt
  if !SourceDigest.isSha256 p.decoderRevision || r.decoderRevision != p.decoderRevision ||
      a.decoderRevision != p.decoderRevision || r.suite != a.suite then throw .differentDecoder
  let spec : String × String × Decoder ← match r.suite with
    | "rot13" => pure (rot13,"cpython-rot13",⟨.obfuscated,false,0⟩)
    | "aes-ctr" => pure (ctr,"cryptography-rust",⟨.encrypted,false,0⟩)
    | "aes-gcm" => pure (gcm,"cryptography-rust",⟨.encrypted,true,16⟩)
    | _ => throw .unknownSuite
  let (src,provider,observed) := spec
  if p.decoder != src then throw .differentDecoder
  if r.python_sha256 != a.pythonRevision || r.provider != provider || r.providerVersion.isEmpty ||
      r.providerVersion != a.providerVersion || !SourceDigest.isSha256 r.providerRevision ||
      r.providerRevision != a.providerRevision then throw .differentProvider
  return observed

structure Evidence where
  external : Bool
  fixed : Bool
  critical : Bool
  reliedOn : Bool
  form : Representation
  controls : List (String × Bool)

def Evidence.use (e : Evidence) : Use (String × Bool) where
  external := e.external = true
  mustRemainFixed := e.fixed = true
  securityRelevant := e.critical = true
  representations := [e.form]
  reliedOn _ := e.reliedOn = true
  controls := e.controls
  detectsModification c := c.2 = true

def meaning (e : Evidence) := RelianceOnConcealedInputWithoutIntegrity e.use

private def duty (name : String) (v : Option Bool) := CheckedInput.require (.unknownDuty name : Error) v

def inspect (p : Project) (source sr rr : String) (a : Policy) : Except Error Evidence := do
  let r := p.receipt
  let d ← decoder p a
  let pub ← (checkPublication "witness-python-protected-edition/1" r.toReceipt source sr rr a.toReview).mapError Error.edition
  if r.carrier != "form" || pub.offered != some r.issued || pub.submitted.admitted != pub.offered ||
      r.transfers.length != r.trials.length then throw .differentDelivery
  for (x,t) in r.transfers.zip r.trials do
    if x.opened != t.wire || x.packetBytes != t.wire.utf8ByteSize + d.tagBytes then throw .differentDelivery
  let outside ← CheckedInput.require .unknownControls a.otherCoveringControls
  if outside.any String.isEmpty || !outside.Nodup then throw .unknownControls
  let mut controls := outside.map (fun name => (name,true))
  if d.authenticated then
    controls := ("authenticated open",← duty "issuerKeyProtected" a.issuerKeyProtected) :: controls
  if pub.submitted.verify then
    controls := ("issued comparison",← duty "issuedReferenceTrusted" a.issuedReferenceTrusted) :: controls
  let critical ← duty "publicationCritical" a.publicationCritical
  return ⟨← duty "external" a.external,← duty "fixed" a.fixed,critical && !pub.submitted.pinned,
    ← duty "reliesOnProtection" a.reliesOnProtection,d.representation,controls⟩

def rule : SourceInspection.Rule Project Policy Error Evidence where
  inspect := inspect
  meaning := meaning
  decideMeaning e := by
    unfold meaning RelianceOnConcealedInputWithoutIntegrity Evidence.use
    infer_instance

end CWE.ProtectedInput.Edition
