import Vulnology.CWE.AddressBinding

namespace CWE

/-- One effective local port. A request for automatic assignment has no port
identity until the resolved positive number is known. -/
structure LocalPort where
  number : Nat
  positive : 0 < number
  bounded : number < 65536
  deriving DecidableEq

structure PortLease (Socket Namespace Transport : Type) where
  socket : Socket
  space : Namespace
  transport : Transport
  address : NetworkAddress
  port : LocalPort
  start : Nat
  stop : Nat
  deriving DecidableEq

variable {Q S N T E I : Type}

def PortLease.active (l : PortLease S N T) (moment : Nat) := l.start ≤ moment ∧ moment < l.stop

/-- Half-open windows must have a common moment, including when either input
has no live instant. -/
def PortLease.overlaps (a b : PortLease S N T) := max a.start b.start < min a.stop b.stop

instance (a b : PortLease S N T) : Decidable (a.overlaps b) :=
  inferInstanceAs (Decidable (_ < _))

theorem PortLease.overlaps_iff (a b : PortLease S N T) :
    a.overlaps b ↔ ∃ t, a.active t ∧ b.active t := by
  unfold overlaps active
  constructor
  · intro h
    exact ⟨max a.start b.start,⟨Nat.le_max_left ..,by omega⟩,Nat.le_max_right ..,by omega⟩
  · rintro ⟨t,⟨_,_⟩,_,_⟩
    omega

/-- Joint admission is stronger than two independent permissions. The
address intersection relation belongs to the reviewed context of the port. -/
structure PortBindingPolicy (Request Socket Namespace Transport : Type) where
  lease : Request → PortLease Socket Namespace Transport
  addressIntersects : Namespace → Transport → NetworkAddress → NetworkAddress → Prop
  permitsTogether : Request → Request → Prop

def PortLease.commonEndpoint (addresses : N → T → NetworkAddress → NetworkAddress → Prop)
    (a b : PortLease S N T) :=
  a.space = b.space ∧ a.transport = b.transport ∧ a.port = b.port ∧
    addresses a.space a.transport a.address b.address

def MultipleBindsToSamePort (p : PortBindingPolicy Q S N T) (first second : Q) : Prop :=
  p.permitsTogether first second ∧ (p.lease first).socket ≠ (p.lease second).socket ∧
    (p.lease first).commonEndpoint p.addressIntersects (p.lease second) ∧
    (p.lease first).overlaps (p.lease second)

theorem PortBindingPolicy.separate_lifetimes {p : PortBindingPolicy Q S N T} {a b}
    (apart : ∀ t, (p.lease a).active t → ¬ (p.lease b).active t) : ¬ MultipleBindsToSamePort p a b := by
  intro h
  obtain ⟨t,first,second⟩ := (PortLease.overlaps_iff ..).mp h.2.2.2
  exact apart t first second

theorem PortBindingPolicy.same_socket {p : PortBindingPolicy Q S N T} {a b}
    (same : (p.lease a).socket = (p.lease b).socket) : ¬ MultipleBindsToSamePort p a b :=
  fun h => h.2.1 same

/-- A different service or an incorrect service identity is a separate
observation linked to this pair. Static admission supplies neither value. -/
structure PortServiceObservation (Request Event Service : Type) where
  through : Event → Request → Request → Prop
  expected : Event → Option Service
  delivered : Event → Option Service
  presented : Event → Option Service

def PortServiceObservation.discrepancy (c : PortServiceObservation Q E I) (a b : Q) (e : E) : Prop :=
  c.through e a b ∧ ∃ actual, c.delivered e = some actual ∧
    ((∃ intended, c.expected e = some intended ∧ intended ≠ actual) ∨
      ∃ identity, c.presented e = some identity ∧ identity ≠ actual)

theorem PortServiceObservation.no_delivery {c : PortServiceObservation Q E I} {a b e}
    (absent : c.delivered e = none) : ¬ c.discrepancy a b e := by
  rintro ⟨_,_,recorded,_⟩
  rw [absent] at recorded
  cases recorded

end CWE
