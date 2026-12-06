import Vulnology.CWE.PortBindingPolicy
import Vulnology.Theories.CheckedInput

namespace CWE.PortReservation

/-- Software-local identities for the reservation ledger. The address labels
below are schedule labels, without platform socket or wildcard semantics. -/
structure Booking extends PortLease Nat Nat Nat where
  agreement : Option Nat
  deriving DecidableEq

inductive AreaPolicy where | exact | includeCommon
  deriving DecidableEq

def commonArea := NetworkAddress.other "calendar" "common"
def AreaPolicy.intersects (p : AreaPolicy) (a b : NetworkAddress) : Bool :=
  a == b || (p == .includeCommon && (a == commonArea || b == commonArea))

inductive Reuse where | exclusive | approvedGroup (group : Nat)
  deriving DecidableEq

structure Rules where
  area : AreaPolicy
  reuse : Reuse
  deriving DecidableEq

inductive Failure where
  | unknownPort | invalidPort (number : Nat) | invalidInterval (start stop : Nat)
  | duplicateSocket | occupied | unreviewedAgreement | differentAgreement
  deriving DecidableEq

inductive Outcome where
  | booked | refused (reason : Failure)
  deriving DecidableEq

structure Receipt where
  socket : Option Nat
  result : Outcome
  deriving DecidableEq

structure Ledger where
  held : List Booking
  history : List Receipt
  deriving DecidableEq

def Rules.addresses (r : Rules) (_space _transport : Nat) (a b : NetworkAddress) : Prop :=
  r.area.intersects a b = true

instance (r : Rules) (n t : Nat) (a b : NetworkAddress) : Decidable (r.addresses n t a b) :=
  inferInstanceAs (Decidable (_ = true))

instance (r : Rules) (a b : PortLease Nat Nat Nat) : Decidable (a.commonEndpoint r.addresses b) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

end CWE.PortReservation
