import Vulnology.Theories.Material
import Vulnology.CWE.NetworkMessageVolume
import Vulnology.CWE.DatagramPublisherReceipt
import Vulnology.Theories.SourceInspectionRule
import Vulnology.Theories.CheckedInput

namespace CWE.NetworkTrafficBudget.Datagram

open PythonSource.FunctionReceipt

structure Attribution where
  choice : Bool
  receiver : String
  actor : String
  canInduce : Option Bool
  deriving Lean.FromJson

structure Allocation where
  actor : String
  window : String
  unit : String
  ceiling : Option Nat
  deriving Lean.FromJson

structure Review extends Approval where
  pythonRevision : String
  selected : Bool
  attribution : Option Attribution
  allocation : Option Allocation
  deriving Lean.FromJson

inductive Error where
  | receipt (reason : ChannelPeers.Error) | differentInterpreter | missingAttribution | differentCall
  | unknownActor | unknownInducibility | missingAllocation | differentActor | differentWindow | differentUnit | missingCeiling
  deriving DecidableEq

/-- The two Boolean calls in the capture are separate windows. Only the
selected call's transmitted application payload belongs to this assessment. -/
structure Evidence where
  actor : String
  transmitted : Nat
  inducible : Bool
  ceiling : Nat

def Evidence.model (e : Evidence) : NetworkTrafficBudget String Unit where
  traffic _ := [⟨e.actor,e.transmitted⟩]
  inducible actor _ := actor = e.actor ∧ e.inducible = true
  allowance _ _ := e.ceiling

abbrev Evidence.finding (e : Evidence) := InsufficientControlOfNetworkMessageVolume e.model e.actor ()

theorem Evidence.finding_iff (e : Evidence) : e.finding ↔ e.inducible = true ∧ e.ceiling < e.transmitted := by
  simp [Evidence.finding, InsufficientControlOfNetworkMessageVolume, Evidence.model, volume, transmissions]

instance (e : Evidence) : Decidable e.finding := decidable_of_iff _ e.finding_iff.symm

def inspect (r : ChannelPeers.Report) (source sr rr : String) (a : Review) : Except Error Evidence := do
  let delivered ← (r.deliveries "witness-python-network-datagrams/1" "AF_INET/SOCK_DGRAM/loopback"
    source sr rr a.toApproval).mapError .receipt
  if a.pythonRevision != r.python_sha256 then throw .differentInterpreter
  let trial := if a.selected then delivered.on else delivered.off
  let attribution ← CheckedInput.require .missingAttribution a.attribution
  if attribution.choice != trial.choice || attribution.receiver != trial.receiver then throw .differentCall
  if attribution.actor.toList.all Char.isWhitespace then throw .unknownActor
  let inducible ← CheckedInput.require .unknownInducibility attribution.canInduce
  let allocation ← CheckedInput.require .missingAllocation a.allocation
  if allocation.actor != attribution.actor then throw .differentActor
  if allocation.window != "one-publisher-call" then throw .differentWindow
  if allocation.unit != "udp-payload-octets" then throw .differentUnit
  let ceiling ← CheckedInput.require .missingCeiling allocation.ceiling
  return ⟨attribution.actor,trial.count,inducible,ceiling⟩

def rule : SourceInspection.Rule ChannelPeers.Report Review Error Evidence where
  inspect := inspect
  meaning := Evidence.finding
  decideMeaning _ := inferInstance

end CWE.NetworkTrafficBudget.Datagram
