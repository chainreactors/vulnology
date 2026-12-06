import Vulnology.Theories.Material
import Vulnology.CWE.KeyExchange
import Vulnology.CWE.TlsSessionObservation

namespace CWE.KeyExchange.TLS

open TLSExchange

/-- Directions identify both the endpoint doing the check and the actual
counterparty. Issuer identities and the local certificate are not substitutes. -/
inductive Direction where | clientToServer | serverToClient
  deriving DecidableEq, Lean.FromJson

def Direction.peer : Direction → String
  | .clientToServer => "server.labels.test" | .serverToClient => "client.labels.test"
def Direction.localName : Direction → String
  | .clientToServer => "client.labels.test" | .serverToClient => "server.labels.test"
def Direction.endpoint (d : Direction) (t : Trial) : Endpoint :=
  match d with | .clientToServer => t.client | .serverToClient => t.server

structure Policy where
  scope : SourcePolicy.Scope
  reportRevision : String
  driverRevision : Option String
  compilerRevision : Option String
  plan : Plan
  direction : Option Direction
  verifier : Option String
  actor : Option String
  operation : Option String
  deriving Lean.FromJson

inductive Error where
  | observation (cause : TLSExchange.Error) | unknownDriver | unknownCompiler | differentDriver
  | missingDirection | differentVerifier | differentActor | wrongOperation | unknownTrial | differentCredential
  deriving DecidableEq

/-- The grounding checks the complete driver's bytes, which ran on the safe
local pipe. These lines bind the selected suite, verified chain, leaf and SAN
to both directed endpoints of this exact replay schema. -/
private def driverContract (src : String) : Bool := Id.run do
  let .ok rows := SourcePhysicalLines.physicalLines src | return false
  let required := [
    "const tls12Suite = tls.TLS_ECDHE_ECDSA_WITH_AES_128_GCM_SHA256",
    "\tif state.Version == tls.VersionTLS12 && state.CipherSuite != tls12Suite {",
    "\tif state.DidResume || len(state.VerifiedChains) == 0 || len(state.PeerCertificates) == 0 {",
    "\tif len(state.VerifiedChains[0]) == 0 || !leaf.Equal(state.VerifiedChains[0][0]) ||",
    "\t\tlen(leaf.DNSNames) != 1 || leaf.VerifyHostname(peer) != nil {",
    "\tresult.Verified = leaf.DNSNames[0]",
    "\treturn result{p, observe(t, client, \"server.labels.test\"), observe(t, server, \"client.labels.test\"), n, got.data}"]
  return required.all fun line => rows.contains line.toList

inductive Evidence where
  | idle (side : Direction)
  | fresh (side : Direction) (version : Version) (verifiedName : String) (agrees : verifiedName = side.peer)

def Evidence.direction : Evidence → Direction | .idle d | .fresh d .. => d
def Evidence.negotiated : Evidence → Option Version | .idle _ => none | .fresh _ v .. => some v
def Evidence.credential : Evidence → Option String | .idle _ => none | .fresh _ _ name _ => some name

def Evidence.model (e : Evidence) : KeyExchange Unit String (Option String) where
  authentication := ⟨fun _ => True,fun _ => e.negotiated.isSome = true,fun _ => True,
    fun _ => e.negotiated.map fun _ => e.direction.peer,fun _ => e.credential,
    fun _ credential actor => credential = some actor, fun _ => e.negotiated.map fun _ => true⟩
  withActor := fun _ actor => e.negotiated.isSome = true ∧ actor = e.direction.peer

def Evidence.certified (e : Evidence) : Prop :=
  (∀ actor, ¬ KeyExchangeWithoutEntityAuthentication e.model () actor) ∧
    (e.negotiated.isSome = true ↔ ∃ actor, e.model.withActor () actor) ∧
    (∀ actor, e.model.withActor () actor → actor = e.direction.peer ∧ e.model.verified () actor)

theorem Evidence.certificate (e : Evidence) : e.certified := by
  cases e with
  | idle d => simp [certified,model,KeyExchangeWithoutEntityAuthentication,negotiated]
  | fresh d v name agrees =>
    subst name
    simp [certified,model,KeyExchangeWithoutEntityAuthentication,negotiated,direction,credential,KeyExchange.verified]

def inspect (r : Report) (src sr rr driver dr : String) (p : Policy) : Except Error Evidence := do
  let observation ← (r.observe src sr rr p.scope p.reportRevision p.plan).mapError Error.observation
  if p.driverRevision != some dr || !SourceDigest.isSha256 dr then throw .unknownDriver
  if p.compilerRevision != some r.go_sha256 then throw .unknownCompiler
  if dr != "9c37bf8efa64b479c38d4c82515b7afc3c1e7c3dc6e9deb2639365ec67ad08fe" || !driverContract driver then
    throw .differentDriver
  let direction ← CheckedInput.require .missingDirection p.direction
  if p.verifier != some direction.localName then throw .differentVerifier
  if p.actor != some direction.peer then throw .differentActor
  if p.operation != some "initial TLS key exchange" then throw .wrongOperation
  let some version := observation.negotiated | return .idle direction
  let trial ← CheckedInput.require .unknownTrial (r.trials.find? (fun t => t.plan.name == p.plan.name))
  let name := (direction.endpoint trial).verified
  if equal : name = direction.peer then return .fresh direction version name equal
  else throw .differentCredential

theorem verified {result : Except Error Evidence} {v : Option Version} {who : String} {name : Option String}
    (ok : result.map (fun e => (e.negotiated,e.direction.peer,e.credential)) = .ok (v,who,name)) :
    ∃ e, result = .ok e ∧ e.certified ∧ e.negotiated = v ∧ e.direction.peer = who ∧ e.credential = name := by
  cases result with
  | error _ => contradiction
  | ok e =>
    obtain ⟨version,rest⟩ := Prod.mk.inj (Except.ok.inj ok)
    obtain ⟨peer,credential⟩ := Prod.mk.inj rest
    exact ⟨e,rfl,e.certificate,version,peer,credential⟩

end CWE.KeyExchange.TLS
