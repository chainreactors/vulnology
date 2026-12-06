import Vulnology.CWE.ResourceAmplification

namespace CWE

/-- Each entry is traffic actually transmitted on behalf of one actor. The
window fixes the metering boundary and unit (e.g. application payload octets). -/
structure NetworkTransmission (Actor : Type) where
  actor : Actor
  amount : Nat

structure NetworkTrafficBudget (Actor Window : Type) where
  traffic : Window → List (NetworkTransmission Actor)
  inducible : Actor → Window → Prop
  allowance : Actor → Window → Nat

namespace NetworkTrafficBudget

def transmissions [DecidableEq A] (m : NetworkTrafficBudget A W) (a : A) (w : W) :=
  (m.traffic w).filter fun event => event.actor == a

def volume [DecidableEq A] (m : NetworkTrafficBudget A W) (a : A) (w : W) :=
  ((m.transmissions a w).map NetworkTransmission.amount).sum

end NetworkTrafficBudget

def InsufficientControlOfNetworkMessageVolume [DecidableEq A] (m : NetworkTrafficBudget A W) (a : A) (w : W) : Prop :=
  m.inducible a w ∧ m.allowance a w < m.volume a w

namespace NetworkTrafficBudget

theorem bounded [DecidableEq A] {m : NetworkTrafficBudget A W} {a : A} {w : W}
    (limit : m.volume a w ≤ m.allowance a w) : ¬ InsufficientControlOfNetworkMessageVolume m a w :=
  fun h => Nat.not_lt_of_ge limit h.2

/-- The parent counts only transmissions in this actor's window. Its asymmetry
comparison also needs compulsory work in comparable units and the authorization gate. -/
def exchange [DecidableEq A] (m : NetworkTrafficBudget A W) (a : A) (w : W)
    (work : NetworkTransmission A → Nat) (gated : Prop) :=
  ResourceExchange.window (a,w) () .produced (m.transmissions a w) NetworkTransmission.amount work
    (m.allowance a w) (m.inducible a w) gated

theorem exchange_iff [DecidableEq A] (m : NetworkTrafficBudget A W) (a : A) (w : W)
    (work : NetworkTransmission A → Nat) (gated : Prop) :
    AsymmetricResourceConsumption (m.exchange a w work gated) ↔
      InsufficientControlOfNetworkMessageVolume m a w ∧
        ((m.transmissions a w).map work).sum < m.volume a w ∧ ¬ gated := by
  rw [exchange, ResourceExchange.window_iff]
  simp only [InsufficientControlOfNetworkMessageVolume, volume, and_assoc]

theorem to_405 [DecidableEq A] {m : NetworkTrafficBudget A W} {a : A} {w : W}
    (work : NetworkTransmission A → Nat) {gated : Prop}
    (bad : InsufficientControlOfNetworkMessageVolume m a w)
    (less : ((m.transmissions a w).map work).sum < m.volume a w) (openGate : ¬ gated) :
    AsymmetricResourceConsumption (m.exchange a w work gated) :=
  (exchange_iff ..).mpr ⟨bad, less, openGate⟩

/-- All entries here are abstract payload counts on one admitted history. -/
def exampleWindow : NetworkTrafficBudget Bool Unit where
  traffic _ := [⟨true, 1⟩, ⟨false, 2⟩, ⟨true, 1⟩]
  inducible _ _ := True
  allowance a _ := if a then 1 else 2

theorem joint_volume : InsufficientControlOfNetworkMessageVolume exampleWindow true () :=
  ⟨trivial, by decide⟩

theorem other_actor_within : ¬ InsufficientControlOfNetworkMessageVolume exampleWindow false () :=
  bounded (by decide)

theorem covered_work :
    InsufficientControlOfNetworkMessageVolume exampleWindow true () ∧
    ¬ AsymmetricResourceConsumption (exampleWindow.exchange true () NetworkTransmission.amount False) :=
  ⟨joint_volume, fun h => Nat.lt_irrefl _ ((exchange_iff ..).mp h).2.1⟩

end NetworkTrafficBudget
end CWE
