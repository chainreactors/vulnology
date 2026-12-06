import Vulnology.Theories.Material
import Vulnology.CWE.EndpointRestriction
import Vulnology.CWE.DatagramPublisherReceipt
import Vulnology.Theories.CheckedAssessment

namespace CWE.ChannelPeers

open PythonSource.FunctionReceipt

structure Review extends Approval where
  protectedUse : Option Bool
  intendedPeers : Option (List String)
  deriving Lean.FromJson

structure Evidence where
  protectedUse : Bool
  reached : Bool → Bool
  intended : Bool → Bool

def Evidence.model (e : Evidence) : EndpointRestriction Unit Unit Bool :=
  ⟨fun _ _ => True, fun _ _ => e.protectedUse = true,
    fun _ _ peer => e.reached peer = true, fun _ _ peer => e.intended peer = true⟩

abbrev Evidence.violation (e : Evidence) := ImproperRestrictionOfChannelToIntendedEndpoints e.model ()

theorem Evidence.violation_iff (e : Evidence) : e.violation ↔ e.protectedUse = true ∧
    ((e.reached false = true ∧ ¬ e.intended false = true) ∨
     (e.reached true = true ∧ ¬ e.intended true = true)) := by
  constructor
  · rintro ⟨_, _, op, peer, reached, unintended⟩
    cases peer with
    | false => exact ⟨op, Or.inl ⟨reached, unintended⟩⟩
    | true => exact ⟨op, Or.inr ⟨reached, unintended⟩⟩
  · rintro ⟨op, first | second⟩
    · exact ⟨(), trivial, op, false, first⟩
    · exact ⟨(), trivial, op, true, second⟩

instance (e : Evidence) : Decidable e.violation := decidable_of_iff _ e.violation_iff.symm

def inspect (r : Report) (source sr rr : String) (a : Review) : Except Error Evidence := do
  let deliveries ← r.deliveries "witness-python-channel-peers/1" "AF_UNIX/SOCK_DGRAM/socketpair"
    source sr rr a.toApproval
  let names := [deliveries.first, deliveries.second]
  let use ← CheckedInput.require .unknownPurpose a.protectedUse
  let intended ← CheckedInput.require .unknownPeers a.intendedPeers
  if !intended.Nodup || !intended.all names.contains then throw .invalidPeerInventory
  let name := fun (b : Bool) => if b then deliveries.second else deliveries.first
  return ⟨use, fun b => [deliveries.off.receiver,deliveries.on.receiver].contains (name b), fun b => intended.contains (name b)⟩

def assess (r source sr rr a) := (inspect r source sr rr a).map fun e => decide e.violation

theorem positive_iff (r source sr rr a) : assess r source sr rr a = .ok true ↔
    ∃ e, inspect r source sr rr a = .ok e ∧ e.violation :=
  CheckedAssessment.positive_iff _ _ _ (fun _ => decide_eq_true_iff)

theorem negative_iff (r source sr rr a) : assess r source sr rr a = .ok false ↔
    ∃ e, inspect r source sr rr a = .ok e ∧ ¬ e.violation :=
  CheckedAssessment.negative_iff _ _ _ (fun _ => decide_eq_true_iff)

theorem error_iff (r source sr rr a reason) : assess r source sr rr a = .error reason ↔
    inspect r source sr rr a = .error reason := CheckedAssessment.error_iff _ _ _

end CWE.ChannelPeers
