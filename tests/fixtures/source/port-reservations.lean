namespace ReservationDesk
open CWE CWE.PortReservation

/-- Resolve an effective port explicitly before constructing a reservation. -/
def port : Option Nat → Except Failure LocalPort
  | none => .error .unknownPort
  | some n => if h : 0 < n ∧ n < 65536 then .ok ⟨n,h.1,h.2⟩ else .error (.invalidPort n)

def compatible (r : Rules) (prior next : Booking) : Except Failure Unit := do
  if !(prior.toPortLease.commonEndpoint r.addresses next.toPortLease) || !(prior.toPortLease.overlaps next.toPortLease) then return
  if prior.socket = next.socket then throw .duplicateSocket
  match r.reuse with
  | .exclusive => throw .occupied
  | .approvedGroup group =>
    let previous ← CheckedInput.require .unreviewedAgreement prior.agreement
    let incoming ← CheckedInput.require .unreviewedAgreement next.agreement
    if previous != group || incoming != group then throw .differentAgreement

/-- The entry point records each outcome. A refusal leaves all prior bookings
in place. Each successful call adds exactly its own confirmed booking. -/
def reserve (rules : Rules) (state : Ledger) (request : Except Failure Booking) : Ledger :=
  match request with
  | .error reason => {state with history := state.history ++ [⟨none,.refused reason⟩]}
  | .ok next =>
    let decision : Except Failure Unit := do
      if next.stop ≤ next.start then throw (.invalidInterval next.start next.stop)
      state.held.forM (fun prior => compatible rules prior next)
    let (held,outcome) := match decision with
      | .ok () => (state.held ++ [next],Outcome.booked)
      | .error cause => (state.held,Outcome.refused cause)
    ⟨held,state.history ++ [⟨some next.socket,outcome⟩]⟩

def trial (r : Rules) (a b : Booking) : Ledger := reserve r (reserve r ⟨[],[]⟩ (.ok a)) (.ok b)

def policy (r : Rules) : PortBindingPolicy Booking Nat Nat Nat where
  lease := Booking.toPortLease
  addressIntersects := r.addresses
  permitsTogether a b := (trial r a b).history = [⟨some a.socket,.booked⟩,⟨some b.socket,.booked⟩]

instance (r : Rules) (a b : Booking) : Decidable (MultipleBindsToSamePort (policy r) a b) :=
  inferInstanceAs (Decidable ((trial r a b).history = [⟨some a.socket,.booked⟩,⟨some b.socket,.booked⟩] ∧
    a.socket ≠ b.socket ∧ a.toPortLease.commonEndpoint r.addresses b.toPortLease ∧ a.toPortLease.overlaps b.toPortLease))

def north := NetworkAddress.other "calendar" "north"
def south := NetworkAddress.other "calendar" "south"
def first : Booking := ⟨⟨10,1,2,north,⟨1200,by decide,by decide⟩,1,5⟩,some 3⟩
def next : Booking := {first with socket := 11, start := 3, stop := 7}
def team : Rules := ⟨.exact,.approvedGroup 3⟩
def privateDesk : Rules := ⟨.exact,.exclusive⟩

end ReservationDesk
