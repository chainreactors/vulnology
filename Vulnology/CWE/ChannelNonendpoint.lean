import Vulnology.CWE.ProtectionMechanism
import Vulnology.CWE.EndpointRestriction

namespace CWE.ChannelBoundary

inductive End where | first | second
  deriving DecidableEq

inductive Duty where | identity (verifier : End) | integrity
  deriving DecidableEq

inductive Capability where | access | influence
  deriving DecidableEq

/-- One channel lifetime at one occurrence. Causal attribution is independent
of the actor's position and effective capability. Multiple causes may coexist. -/
structure Context (Occurrence Channel Actor : Type) where
  established : Occurrence → Channel → Prop
  endpoint : Occurrence → Channel → End → Actor
  capable : Occurrence → Channel → Actor → Capability → Prop
  enabledBy : Occurrence → Channel → Duty → Actor → Capability → Prop

def Context.outside (m : Context O C A) (o : O) (c : C) (actor : A) : Prop :=
  actor ≠ m.endpoint o c .first ∧ actor ≠ m.endpoint o c .second

structure Model (Occurrence Channel Actor Control : Type) extends Context Occurrence Channel Actor where
  defenses : Protection (Occurrence × Channel) Duty Control

end CWE.ChannelBoundary

namespace CWE
open ChannelBoundary

/-- CWE-300. A required identity or integrity protection fails on this channel
and allows the same actor outside both endpoints to access or influence it. -/
def ChannelAccessibleByNonEndpoint (m : Model O C A K) (o : O) : Prop :=
  ∃ c actor duty cap, m.established o c ∧ m.outside o c actor ∧
    ProtectionMechanismFailure m.defenses (o,c) duty ∧ m.capable o c actor cap ∧ m.enabledBy o c duty actor cap

namespace ChannelBoundary

theorem defended {m : Model O C A K} {o}
    (adequate : ∀ c, m.established o c → ∀ duty, m.defenses.Covered (o,c) duty) :
    ¬ ChannelAccessibleByNonEndpoint m o := by
  rintro ⟨c, _, duty, _, channel, _, gap, _⟩
  exact gap.2 (adequate c channel duty)

theorem no_capability {m : Model O C A K} {o}
    (none : ∀ c, m.established o c → ∀ a, m.outside o c a → ∀ cap, ¬ m.capable o c a cap) :
    ¬ ChannelAccessibleByNonEndpoint m o := by
  rintro ⟨c, a, _, cap, channel, outside, _, effective, _⟩
  exact none c channel a outside cap effective

theorem independent_capability {m : Model O C A K} {o}
    (independent : ∀ c a d cap, m.outside o c a → m.capable o c a cap → ¬ m.enabledBy o c d a cap) :
    ¬ ChannelAccessibleByNonEndpoint m o := by
  rintro ⟨c, a, d, cap, _, outside, _, actual, attributed⟩
  exact independent c a d cap outside actual attributed

theorem to_923 {m : Model O C A K} {o} (p : EndpointRestriction O C A)
    (finding : ChannelAccessibleByNonEndpoint m o)
    (scope : ∀ c, m.established o c → p.established o c ∧ p.protectedOperation o c)
    (admission : ∀ c a d cap, m.capable o c a cap → m.enabledBy o c d a cap → p.admits o c a)
    (intent : ∀ c a, m.outside o c a → ¬ p.intended o c a) :
    ImproperRestrictionOfChannelToIntendedEndpoints p o := by
  obtain ⟨c, a, d, cap, occurs, external, _, actual, cause⟩ := finding
  obtain ⟨established, protectedOp⟩ := scope c occurs
  exact ⟨c, established, protectedOp, a, admission c a d cap actual cause, intent c a external⟩

/-- An abstract capability table supplies a witness for any of the three
duties. A successful expected-peer delivery may coexist with this table. -/
def scenario (d : Duty) (cap : Capability) : Model Unit Unit Nat Unit where
  established _ _ := True
  endpoint _ _ s := match s with | .first => 1 | .second => 2
  capable _ _ a k := a = 3 ∧ k = cap
  enabledBy _ _ duty a k := duty = d ∧ a = 3 ∧ k = cap
  defenses := ⟨fun _ _ => True, fun _ _ => True, fun _ _ => True, fun _ _ duty => duty ≠ d⟩

theorem gap_allows (d : Duty) (cap : Capability) : ChannelAccessibleByNonEndpoint (scenario d cap) () := by
  refine ⟨(), 3, d, cap, trivial, ⟨of_decide_eq_true (rfl : decide ((3 : Nat) ≠ 1) = true), of_decide_eq_true (rfl : decide ((3 : Nat) ≠ 2) = true)⟩, ⟨trivial, ?_⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩
  rintro ⟨_, _, _, adequate⟩
  exact adequate rfl

def restricted : EndpointRestriction Unit Unit Nat :=
  ⟨fun _ _ => True, fun _ _ => True, fun _ _ a => a = 1 ∨ a = 2, fun _ _ a => a = 1 ∨ a = 2⟩

/-- An outside ability need not give admission as a participating peer. -/
theorem without_peer_admission :
    ChannelAccessibleByNonEndpoint (scenario .integrity .influence) () ∧
    ¬ ImproperRestrictionOfChannelToIntendedEndpoints restricted () :=
  ⟨gap_allows .., contained_peers_exclude_923 (fun _ _ _ _ actual => actual)⟩

structure Delivery where
  peer : Nat
  sent : String
  received : String

def Delivery.matches (r : Delivery) (m : Model Unit Unit Nat Unit) : Prop :=
  r.peer = m.endpoint () () .second ∧ r.sent = r.received

def guarded : Model Unit Unit Nat Unit :=
  { scenario .integrity .influence with capable := fun _ _ _ _ => False }

theorem same_delivery (label : String) :
    ∃ r : Delivery, r.sent = label ∧ r.matches guarded ∧ r.matches (scenario .integrity .influence) ∧
      ¬ ChannelAccessibleByNonEndpoint guarded () ∧ ChannelAccessibleByNonEndpoint (scenario .integrity .influence) () :=
  ⟨⟨2,label,label⟩, rfl, ⟨rfl,rfl⟩, ⟨rfl,rfl⟩, no_capability (fun _ _ _ _ _ => id), gap_allows ..⟩

end ChannelBoundary
end CWE
