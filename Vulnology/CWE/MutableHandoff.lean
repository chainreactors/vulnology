import Vulnology.Theories.Material

namespace CWE.MutableHandoff

inductive Channel where
  | argument | returned
  deriving DecidableEq, Lean.FromJson

/-- One attempted handoff. Object identifiers are identities in a common heap.
The original set describes the product data before the transfer. The writable
set includes mutable subobjects reachable through the delivered value. -/
structure Delivery (Actor Object : Type) where
  channel : Channel
  recipient : Option Actor
  original : List Object
  writable : List Object

def Delivery.Shared (d : Delivery Actor Object) (o : Object) : Prop :=
  o ∈ d.original ∧ o ∈ d.writable

def Violates (q : Channel) (d : Delivery Actor Object) (untrusted : Actor → Prop) : Prop :=
  d.channel = q ∧ ∃ a, d.recipient = some a ∧ untrusted a ∧ ∃ o, d.Shared o

def PassingMutableObjectsToUntrustedMethod (d : Delivery Actor Object) (u : Actor → Prop) : Prop :=
  Violates .argument d u
def ReturningMutableObjectToUntrustedCaller (d : Delivery Actor Object) (u : Actor → Prop) : Prop :=
  Violates .returned d u

theorem no_delivery_excludes {q} {d : Delivery Actor Object} {u} (absent : d.recipient = none) :
    ¬ Violates q d u := by
  rintro ⟨_, a, delivered, _⟩
  rw [absent] at delivered
  cases delivered

theorem isolated_excludes {q} {d : Delivery Actor Object} {u}
    (isolated : ∀ o, o ∈ d.original → o ∉ d.writable) : ¬ Violates q d u := by
  rintro ⟨_, _, _, _, o, original, writable⟩
  exact isolated o original writable

theorem trusted_recipient_excludes {q} {d : Delivery Actor Object} {u : Actor → Prop}
    (trusted : ∀ a, d.recipient = some a → ¬ u a) : ¬ Violates q d u := by
  rintro ⟨_, a, delivered, untrusted, _⟩
  exact trusted a delivered untrusted

end CWE.MutableHandoff
