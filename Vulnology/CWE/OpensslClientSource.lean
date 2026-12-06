import Vulnology.Theories.Material
import Vulnology.CWE.OpensslCertificate
import Vulnology.CWE.OpensslContext
import Vulnology.Theories.SourceInspectionRule
import Vulnology.Theories.SourceByteSpan
import Vulnology.Theories.SourceDigest
import Vulnology.Theories.SourcePolicy

namespace CWE.OpenSSL.Gallery

structure Toolchain where
  clang : String
  translation : String
  ssl : String
  crypto : String
  deriving Lean.FromJson, BEq

structure Observation where
  version : String
  contextInherited : Bool
  host : String
  complete : Bool
  peerPresent : Bool
  verifiesPeer : Bool
  resultOK : Bool
  admitted : Bool
  gateMask : Option Nat
  deriving Lean.FromJson

structure Report where
  format : String
  sourceRevision : String
  entry : String
  toolchain : Toolchain
  sites : List Nat
  observed : Observation
  deriving Lean.FromJson

structure Review where
  scope : SourcePolicy.Scope
  reportRevision : String
  toolchain : Toolchain
  libraryVersion : String
  host : Option String
  operation : String
  deriving Lean.FromJson

inductive Error where
  | differentSource | differentReport | differentScope | differentToolchain | differentSites
  | unknownHost | differentHost | differentContext | differentPeer | incompleteGate | differentOperation
  deriving DecidableEq

private def sourceCalls := ["SSL_CTX_set_verify(ctx, SSL_VERIFY_PEER, NULL)", "SSL_new(ctx)",
  "SSL_set1_host(ssl, \"gallery.example\")", "SSL_get0_peer_certificate(ssl)", "SSL_is_init_finished(ssl)",
  "SSL_get_verify_mode(ssl) & SSL_VERIFY_PEER", "SSL_get_verify_result(ssl) == X509_V_OK",
  "int admitted = admits_peer(complete, peer != NULL, verifies_peer, result_ok)"]

private def binds (source : String) (sites : List Nat) : Bool :=
  sites.length == sourceCalls.length && decide (sites.Pairwise (· < ·)) && (sites.zip sourceCalls).all (fun (pos, call) =>
    (SourceByteSpan.mk pos (pos + call.utf8ByteSize)).read source == some call)

def observe (r : Report) (source sr rr : String) (p : Review) : Except Error Observation := do
  if !SourceDigest.isSha256 sr || r.sourceRevision != sr || p.scope.revision != sr then throw .differentSource
  if !SourceDigest.isSha256 rr || p.reportRevision != rr || r.format != "witness-gallery-openssl/1" then throw .differentReport
  if p.scope.language != "c" || r.entry != p.scope.callable || r.entry != "main" then throw .differentScope
  let tools := r.toolchain
  if tools != p.toolchain || ![tools.clang,tools.translation,tools.ssl,tools.crypto].all SourceDigest.isSha256 ||
      p.libraryVersion.isEmpty || p.libraryVersion != r.observed.version then throw .differentToolchain
  if !binds source r.sites then throw .differentSites
  let o := r.observed
  let host ← CheckedInput.require .unknownHost p.host
  if host != "gallery.example" || o.host != host then throw .differentHost
  if !o.contextInherited || !o.verifiesPeer then throw .differentContext
  if o.complete || o.peerPresent || !o.resultOK || o.admitted then throw .differentPeer
  if o.gateMask != some 32768 then throw .incompleteGate
  return o

/-- Every peer-use observation compatible with the measured admission result
is outside CWE-599. This quantifies over all independent validity policies. -/
def ExcludesUse (o : Observation) : Prop :=
  ∀ e : PeerUse, e.used.isSome = o.admitted → ¬ MissingValidationOfOpenSSLCertificate e

theorem excludes_iff (o : Observation) : ExcludesUse o ↔ o.admitted = false := by
  constructor
  · intro excludes
    cases h : o.admitted with
    | false => rfl
    | true => exact False.elim (excludes (useWith none true) (by rw [h]; rfl) absent_inquiry)
  · intro denied e consistent finding
    rw [denied] at consistent
    exact Bool.noConfusion (consistent.symm.trans finding.1)

instance (o : Observation) : Decidable (ExcludesUse o) := decidable_of_iff _ (excludes_iff o).symm

/-- The bit index is the four input flags in source order. Only the all-true
tuple admits. The native caller evaluates the very same function 16 times. -/
def CompleteGate (o : Observation) : Prop :=
  ∀ index : Fin 16, o.gateMask.map (fun mask => mask.testBit index.val) = some (decide (index.val = 15))

instance (o : Observation) : Decidable (CompleteGate o) := by unfold CompleteGate; infer_instance

def peerRule : SourceInspection.Rule Report Review Error Observation where
  inspect r source sr rr p := do
    let o ← observe r source sr rr p
    if p.operation != "peer-admission" then throw .differentOperation
    return o
  meaning o := ExcludesUse o ∧ CompleteGate o
  decideMeaning _ := inferInstance

structure Selection where
  events : List Event
  index : Nat

def contextRule : SourceInspection.Rule Report Review Error Selection where
  inspect r source sr rr p := do
    let _ ← observe r source sr rr p
    let events := [Event.writeContext 0, .beginSSL 0 1, .writeSSL 1]
    match p.operation with
    | "configure-context" => return ⟨events, 0⟩
    | "create-session" => return ⟨events, 1⟩
    | "configure-session-host" => return ⟨events, 2⟩
    | _ => throw .differentOperation
  meaning s := OpenSSLContextModifiedAfterSSLCreation s.events 0 s.index
  decideMeaning _ := inferInstance

end CWE.OpenSSL.Gallery
