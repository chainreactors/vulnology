import Vulnology.Theories.Material
import Vulnology.CWE.AddressBinding
import Vulnology.Theories.PythonFunctionReceipt
import Vulnology.Theories.CheckedAssessment

namespace CWE.AddressBinding

open PythonSource.FunctionReceipt

structure Report extends Header where
  operand : SourceByteSpan
  requested : String
  observed : String
  octets : List Nat
  assignedPort : Bool
  transport : String
  deriving Lean.FromJson

structure Review extends Approval where
  address : String
  remoteCapable : Option Bool
  deriving Lean.FromJson

inductive Error where
  | header (why : PythonSource.FunctionReceipt.Error) | invalidSource | wrongInvocation | invalidAddress
  | differentAssignment | missingBind | wrongTransport | unknownResourceRole
  deriving DecidableEq

structure Evidence where
  address : NetworkAddress
  remote : Bool

def Evidence.model (e : Evidence) : ResourceBinding Unit Unit :=
  ⟨fun _ => e.remote = true, fun _ _ addr => addr = e.address⟩

abbrev Evidence.violation (e : Evidence) := BindingToUnrestrictedIPAddress e.model () ()

instance (e : Evidence) : Decidable e.violation := by
  unfold Evidence.violation BindingToUnrestrictedIPAddress Evidence.model
  infer_instance

private def address (r : Report) : Except Error NetworkAddress := do
  let [a,b,c,d] := r.octets | throw .invalidAddress
  if String.intercalate "." (r.octets.map toString) != r.observed then throw .invalidAddress
  if h : a < 256 ∧ b < 256 ∧ c < 256 ∧ d < 256 then
    return .ipv4 ⟨a,h.1⟩ ⟨b,h.2.1⟩ ⟨c,h.2.2.1⟩ ⟨d,h.2.2.2⟩
  else throw .invalidAddress

def inspect (r : Report) (source sr rr : String) (a : Review) : Except Error Evidence := do
  (r.toHeader.check "witness-python-address-binding/1" source sr rr a.toApproval).mapError Error.header
  let spelling ← CheckedInput.require .invalidSource (r.operand.read source)
  let channel ← match r.parameters with
    | [socket, param] =>
      if spelling == param && SourceByteSpan.identifier source r.operand.start_byte param then pure socket
      else throw .invalidSource
    | [socket] =>
      if spelling == "\"" ++ r.requested ++ "\"" || spelling == "'" ++ r.requested ++ "'" then pure socket
      else throw .invalidSource
    | _ => throw .invalidSource
  if !SourceByteSpan.identifier source r.bodySite channel ||
      !PythonSource.codeBetween source r.bodySite r.operand.start_byte (channel ++ ".bind((") ||
      !PythonSource.codeToEnd source r.operand.end_byte ",0))" then throw .invalidSource
  if r.transport != "AF_INET/SOCK_STREAM" then throw .wrongTransport
  if a.address != r.requested then throw .wrongInvocation
  if !r.assignedPort then throw .missingBind
  if r.observed != r.requested then throw .differentAssignment
  let assigned ← address r
  let remote ← CheckedInput.require .unknownResourceRole a.remoteCapable
  return ⟨assigned, remote⟩

def assess (r source sr rr a) := (inspect r source sr rr a).map fun e => decide e.violation

theorem positive_iff (r source sr rr a) : assess r source sr rr a = .ok true ↔
    ∃ e, inspect r source sr rr a = .ok e ∧ e.violation :=
  CheckedAssessment.positive_iff _ _ _ (fun _ => decide_eq_true_iff)

theorem negative_iff (r source sr rr a) : assess r source sr rr a = .ok false ↔
    ∃ e, inspect r source sr rr a = .ok e ∧ ¬ e.violation :=
  CheckedAssessment.negative_iff _ _ _ (fun _ => decide_eq_true_iff)

theorem error_iff (r source sr rr a reason) : assess r source sr rr a = .error reason ↔
    inspect r source sr rr a = .error reason := CheckedAssessment.error_iff _ _ _

end CWE.AddressBinding
