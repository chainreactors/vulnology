import Vulnology.Theories.Material
import Vulnology.CWE.ChannelNonendpoint
import Vulnology.CWE.KeyExchangeSource

namespace CWE.ChannelBoundary.TLS

open TLSExchange
open KeyExchange.TLS (Direction)

structure Assumptions where
  authenticAuthority : Prop
  privateEndpointKeys : Prop
  correctGoTLS : Prop
  recordAEAD : Version → Prop

def Assumptions.hold (t : Assumptions) (v : Version) :=
  t.authenticAuthority ∧ t.privateEndpointKeys ∧ t.correctGoTLS ∧ t.recordAEAD v

structure Record where
  version : Version
  client : KeyExchange.TLS.Evidence
  server : KeyExchange.TLS.Evidence
  versionAtClient : client.negotiated = some version
  versionAtServer : server.negotiated = some version
  atClient : client.model.verified () Direction.clientToServer.peer
  atServer : server.model.verified () Direction.serverToClient.peer

def Record.sufficient (r : Record) (t : Assumptions) : Duty → Prop
  | .identity .first => r.client.negotiated = some r.version ∧ r.client.model.verified () Direction.clientToServer.peer ∧
      t.authenticAuthority ∧ t.privateEndpointKeys ∧ t.correctGoTLS
  | .identity .second => r.server.negotiated = some r.version ∧ r.server.model.verified () Direction.serverToClient.peer ∧
      t.authenticAuthority ∧ t.privateEndpointKeys ∧ t.correctGoTLS
  | .integrity => t.privateEndpointKeys ∧ t.correctGoTLS ∧ t.recordAEAD r.version

/-- Unmeasured outsider capabilities and their causes remain arbitrary.
The protection claim is confined to these endpoints' application records. -/
def Record.channel (r : Record) (t : Assumptions) (actual : String → Capability → Prop)
    (cause : Duty → String → Capability → Prop) : Model Unit Unit String Duty where
  established _ _ := True
  endpoint _ _ s := match s with | .first => Direction.clientToServer.localName | .second => Direction.serverToClient.localName
  capable _ _ := actual
  enabledBy _ _ := cause
  defenses := ⟨fun _ _ => True, fun mechanism duty => mechanism = duty, fun _ _ => True,
    fun _ _ duty => r.sufficient t duty⟩

def Record.certified (r : Record) : Prop :=
  ∀ t : Assumptions, t.hold r.version → ∀ actual cause, ¬ ChannelAccessibleByNonEndpoint (r.channel t actual cause) ()

theorem Record.certificate (r : Record) : r.certified := by
  rintro t ⟨authority, keys, implementation, records⟩ actual cause
  apply defended
  intro c channel duty
  refine ⟨duty, rfl, trivial, ?_⟩
  cases duty with
  | integrity => exact ⟨keys,implementation,records⟩
  | identity verifier =>
    cases verifier with
    | first => exact ⟨r.versionAtClient,r.atClient,authority,keys,implementation⟩
    | second => exact ⟨r.versionAtServer,r.atServer,authority,keys,implementation⟩

structure Contract where
  layer : String
  goVersion : String
  compilerRevision : String
  driverRevision : String
  authority : Option String
  privateKeys : Option String
  implementation : Option String
  tls12 : Option String
  tls13 : Option String
  deriving Lean.FromJson

structure Review where
  scope : SourcePolicy.Scope
  reportRevision : String
  plan : Plan
  driverRevision : Option String
  compilerRevision : Option String
  contractRevision : Option String
  deriving Lean.FromJson

def Review.forDirection (p : Review) (d : Direction) : KeyExchange.TLS.Policy :=
  ⟨p.scope,p.reportRevision,p.driverRevision,p.compilerRevision,p.plan,some d,some d.localName,some d.peer,
   some "initial TLS key exchange"⟩

structure Material where
  report : Report
  driver : String
  driverRevision : String
  contract : Contract
  contractRevision : String

inductive Error where
  | exchange (cause : KeyExchange.TLS.Error) | noApplicationRecord | differentSession
  | unknownContract | differentBuild | wrongLayer | unknownAuthority | unknownKeyCustody
  | unknownImplementation | unknownRecordAssurance
  deriving DecidableEq

private theorem peer_verified (e : KeyExchange.TLS.Evidence) (v : Version) (d : Direction)
    (fresh : e.negotiated = some v) (side : e.direction = d) : e.model.verified () d.peer := by
  subst d
  apply (e.certificate.2.2 e.direction.peer ?_).2
  exact ⟨by rw [fresh]; rfl, rfl⟩

def inspect (m : Material) (source sr rr : String) (p : Review) : Except Error Record := do
  let read (d : Direction) := (KeyExchange.TLS.inspect m.report source sr rr m.driver m.driverRevision
    (p.forDirection d)).mapError Error.exchange
  let client ← read .clientToServer
  let server ← read .serverToClient
  if !p.plan.deliver then throw .noApplicationRecord
  match fresh : client.negotiated with
  | none => throw .noApplicationRecord
  | some v =>
    if other : server.negotiated = some v then
      if sides : client.direction = .clientToServer ∧ server.direction = .serverToClient then
        let c := m.contract
        if !SourceDigest.isSha256 m.contractRevision || p.contractRevision != some m.contractRevision then throw .unknownContract
        if c.goVersion != m.report.go || c.compilerRevision != m.report.go_sha256 || c.driverRevision != m.driverRevision then
          throw .differentBuild
        if c.layer != "TLS application record" then throw .wrongLayer
        if c.authority != some "local trust root correctly binds the two reviewed endpoint names" then throw .unknownAuthority
        if c.privateKeys != some "endpoint credentials and traffic keys remain with the trusted TLS participants" then
          throw .unknownKeyCustody
        if c.implementation != some "reviewed Go crypto/tls correctly verifies handshake and authenticated records" then
          throw .unknownImplementation
        let assurance := match v with
          | .tls12 => c.tls12 == some "TLS_ECDHE_ECDSA_WITH_AES_128_GCM_SHA256 authenticated records (RFC 5288 and RFC 5289)"
          | .tls13 => c.tls13 == some "negotiated TLS 1.3 AEAD authenticates records (RFC 8446 section 5.2)"
        if !assurance then throw .unknownRecordAssurance
        return ⟨v,client,server,fresh,other,peer_verified client v _ fresh sides.1,peer_verified server v _ other sides.2⟩
      else throw .differentSession
    else throw .differentSession

theorem checked {result : Except Error Record} {v : Version} (ok : result.map (·.version) = .ok v) :
    ∃ r, result = .ok r ∧ r.version = v ∧ r.certified := by
  cases result with
  | error _ => contradiction
  | ok r => exact ⟨r,rfl,Except.ok.inj ok,r.certificate⟩

end CWE.ChannelBoundary.TLS
