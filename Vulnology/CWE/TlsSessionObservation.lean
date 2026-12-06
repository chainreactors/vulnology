import Vulnology.Theories.Material
import Vulnology.Theories.SourceByteSpan
import Vulnology.Theories.SourceDigest
import Vulnology.Theories.SourcePolicy

namespace CWE.TLSExchange

inductive Version where | tls12 | tls13
  deriving DecidableEq, BEq, Lean.FromJson

def Version.read : Nat → Option Version | 771 => some .tls12 | 772 => some .tls13 | _ => none

inductive Phase where | handshake | application
  deriving DecidableEq, BEq, Lean.FromJson

structure Bounds where
  min : Nat
  max : Nat
  deriving BEq, Lean.FromJson

def Bounds.valid (b : Bounds) := (Version.read b.min).isSome && (Version.read b.max).isSome && b.min ≤ b.max

structure Plan where
  name : String
  client : Bounds
  server : Bounds
  connect : Bool
  deliver : Bool
  deriving BEq, Lean.FromJson

structure Endpoint where
  complete : Bool
  version : Nat
  verified : String
  resumed : Bool
  deriving BEq, Lean.FromJson

structure Trial where
  plan : Plan
  client : Endpoint
  server : Endpoint
  written : Nat
  received : String
  deriving Lean.FromJson

structure Report where
  format : String
  sourceRevision : String
  entry : String
  bindings : List String
  go_sha256 : String
  go : String
  transport : String
  trials : List Trial
  deriving Lean.FromJson

inductive Error where
  | unknownFormat | unknownCompiler | sourceBinding | reportBinding | wrongCallable | invalidBody | wrongTransport
  | invalidPlan | duplicateTrial | unobservedTrial | differentPlan | invalidEndpoint | differentNegotiation | invalidDelivery
  deriving DecidableEq

private def Report.body (r : Report) : Option String := do
  let [peer,connect,deliver,label] := r.bindings | none
  let names := r.entry :: r.bindings
  if !names.Nodup || names.contains "err" || !names.all (fun n => SourceByteSpan.identifier n 0 n) then none
  else return "package exchange\n\nimport \"crypto/tls\"\n\nfunc " ++ r.entry ++ "(" ++ peer ++ " *tls.Conn, " ++
    connect ++ ", " ++ deliver ++ " bool, " ++ label ++ " []byte) (int, error) {\n\tif !" ++ connect ++
    " {\n\t\treturn 0, nil\n\t}\n\tif err := " ++ peer ++ ".Handshake(); err != nil {\n\t\treturn 0, err\n\t}\n\tif !" ++
    deliver ++ " {\n\t\treturn 0, nil\n\t}\n\treturn " ++ peer ++ ".Write(" ++ label ++ ")\n}\n"

/-- A verified version may be selected at either specified phase. -/
structure Observation where
  negotiated : Option Version
  delivered : Bool

def Observation.atPhase (o : Observation) : Phase → Option Version
  | .handshake => o.negotiated
  | .application => if o.delivered then o.negotiated else none

private def admissible (b : Bounds) (raw : Nat) := b.min ≤ raw && raw ≤ b.max

def Trial.observe (t : Trial) : Except Error Observation := do
  let p := t.plan
  if p.name.toList.all Char.isWhitespace || !p.client.valid || !p.server.valid then throw .invalidPlan
  if !p.connect then
    let idle : Endpoint := ⟨false, 0, "", false⟩
    if t.client != idle || t.server != idle then throw .invalidEndpoint
    if t.written != 0 || !t.received.isEmpty then throw .invalidDelivery
    return ⟨none, false⟩
  if !t.client.complete || !t.server.complete || t.client.resumed || t.server.resumed ||
      t.client.verified != "server.labels.test" || t.server.verified != "client.labels.test" then throw .invalidEndpoint
  let v ← CheckedInput.require .differentNegotiation (Version.read t.client.version)
  if t.client.version != t.server.version || !admissible p.client t.client.version || !admissible p.server t.server.version
      then throw .differentNegotiation
  if t.written != (if p.deliver then 6 else 0) || t.received != (if p.deliver then "indigo" else "") then
    throw .invalidDelivery
  return ⟨some v, p.deliver⟩

def Report.observe (r : Report) (source sr rr : String) (scope : SourcePolicy.Scope) (pinned : String)
    (selected : Plan) : Except Error Observation := do
  if r.format != "witness-go-negotiated-protocol/1" then throw .unknownFormat
  if r.go.toList.all Char.isWhitespace || !SourceDigest.isSha256 r.go_sha256 then throw .unknownCompiler
  if !SourceDigest.isSha256 sr || r.sourceRevision != sr || scope.revision != sr then throw .sourceBinding
  if !SourceDigest.isSha256 rr || pinned != rr then throw .reportBinding
  if scope.language != "go" || scope.callable != r.entry then throw .wrongCallable
  if r.body != some source then throw .invalidBody
  if r.transport != "net.Pipe/tls/initial-mutual-cert" then throw .wrongTransport
  if !(r.trials.map (·.plan.name)).Nodup then throw .duplicateTrial
  let rows ← r.trials.mapM (fun t => do return (t.plan, ← t.observe))
  let (plan, observation) ← CheckedInput.require .unobservedTrial (rows.find? (fun x => x.1.name == selected.name))
  if plan != selected then throw .differentPlan
  return observation

end CWE.TLSExchange
