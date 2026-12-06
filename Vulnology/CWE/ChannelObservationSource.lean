import Vulnology.CWE.ChannelObservation
import Vulnology.Theories.CheckedInput

namespace CWE.Channel

variable {Run Fact Actor View Path : Type}

/-- The mapped executions receive this specific public projection. Comparable
runs must agree on their approved inputs. Other receivers or views need their
own evidence before this theorem can be used. -/
structure Matches (d : ObservableDifference Run Fact Actor View) (observe : Run → View)
    (comparable : Run → Run → Prop) : Prop where
  context : ∀ r a b, d.intendedSame r a b → comparable a b
  received : ∀ r a, d.observation r a = some (observe a)

theorem excludes_mapped (m : Use Run Fact Actor View Path) {observe : Run → View} {comparable : Run → Run → Prop}
    (bound : ∀ p, Matches (m.difference p) observe comparable)
    (uniform : ∀ a b, comparable a b → observe a = observe b) : ¬ CovertChannel m := by
  rintro ⟨p, s, r, a, b, transfer⟩
  apply uniform_excludes_transfer _ transfer
  intro same
  rw [(bound p).received, (bound p).received, uniform a b ((bound p).context r a b same)]

inductive ReviewError where
  | unknownDesign | missingLeft | missingRight
  deriving DecidableEq, Repr

def reviewDesign (record : Option Bool) : Except ReviewError Bool :=
  CheckedInput.require .unknownDesign record

/-- Two absent records do not establish equal observations. -/
def compareReceived {View : Type} [DecidableEq View] (left right : Option View) : Except ReviewError Bool := do
  let a ← CheckedInput.require .missingLeft left
  let b ← CheckedInput.require .missingRight right
  return decide (a = b)

theorem received_equal_iff {View : Type} [DecidableEq View] (left right : Option View) :
    compareReceived left right = .ok true ↔ ∃ v, left = some v ∧ right = some v := by
  cases left <;> cases right <;> simp [compareReceived, CheckedInput.require, Except.bind, Bind.bind, pure, Except.pure, eq_comm]

end CWE.Channel
