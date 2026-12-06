import Vulnology.Theories.Material
import Vulnology.CWE.RemoteCallTimeout
import Vulnology.Theories.PythonFunctionReceipt
import Vulnology.Theories.SourceInspectionRule

namespace CWE.PeerRead
open PythonSource.FunctionReceipt

structure Configuration where
  ambient : String
  configure : Bool
  argument : String
  deriving Lean.FromJson, DecidableEq, BEq

structure Trial extends Configuration where
  effective : String
  received : List Nat
  deriving Lean.FromJson

structure Report extends Header where
  transport : String
  peer : String
  trials : List Trial
  deriving Lean.FromJson

structure Review extends Approval where
  configuration : Configuration
  peerIsRemote : Option Bool
  deriving Lean.FromJson

inductive Error where
  | header (why : PythonSource.FunctionReceipt.Error) | wrongBody | wrongPeer | unknownTarget
  | missingCall | ambiguousCall | unknownTimeout | differentTimeout | differentReply
  deriving DecidableEq

structure Evidence where
  remote : Bool
  limit : CallTimeout

abbrev Evidence.violation (e : Evidence) :=
  SynchronousAccessWithoutTimeout (RemoteAccess.observed True (e.remote = true) e.limit) ()

instance (e : Evidence) : Decidable e.violation :=
  decidable_of_iff (True ∧ e.remote = true ∧ e.limit.unbounded) (RemoteAccess.observed_iff ..).symm

/-- Seconds supported by this replay. The blocking setting is interpreted
at its actual origin, including when the callee explicitly clears a timer. -/
private def limitOf (explicit : Bool) : String → Except Error CallTimeout
  | "blocking" => .ok (if explicit then .infinite else .absent)
  | "0" => .ok (.finite 0)
  | "1" => .ok (.finite 1)
  | "2" => .ok (.finite 2)
  | _ => .error .unknownTimeout

def inspect (r : Report) (source sr rr : String) (a : Review) : Except Error Evidence := do
  (r.toHeader.check "witness-python-peer-read/1" source sr rr a.toApproval).mapError Error.header
  if r.parameters != ["channel","configure","timeout"] ||
      (SourceByteSpan.mk r.bodySite source.utf8ByteSize).read source !=
        some "if configure:\n        channel.settimeout(timeout)\n    return channel.gettimeout(), channel.recv(1)\n" then
    throw .wrongBody
  if r.transport != "AF_INET/SOCK_STREAM" || r.peer != "loopback process" then throw .wrongPeer
  let remote ← CheckedInput.require .unknownTarget a.peerIsRemote
  let t ← CheckedInput.lookupUnique .missingCall .ambiguousCall a.configuration
    (r.trials.map fun t => (t.toConfiguration,t))
  let inherited ← limitOf false t.ambient
  let configured ← limitOf true t.argument
  if t.effective != (if t.configure then t.argument else t.ambient) then throw .differentTimeout
  if t.received != [84] then throw .differentReply
  return ⟨remote,if t.configure then configured else inherited⟩

def rule : SourceInspection.Rule Report Review Error Evidence where
  inspect := inspect
  meaning := Evidence.violation
  decideMeaning _ := inferInstance

end CWE.PeerRead
