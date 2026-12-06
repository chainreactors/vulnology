import Vulnology.CWE.LengthField
import Vulnology.Mod.StructuralConsistency

namespace CWE.ParsedLength

private def parts (p : ParsedLength) : List (Nat × Int) :=
  [(p.field, p.declared), (p.payload, p.measured)]

def consistency (m : HandlingObservation I W V ParsedLength) : StructuralConsistency I W V (Nat × Int) where
  observed := {
    flow := m.flow
    received := m.received
    intended := m.intended
    observes := fun i w v es => ∃ p, m.observes i w v p ∧ es = parts p }
  structural _ _ := True
  identity := Prod.fst
  mustAgree i es := ∃ w v p, m.observes i w v p ∧ es = parts p
  consistent _ es := es.Pairwise (fun a b => a.2 = b.2)

theorem distinct_mismatch_violates_consistency {m : HandlingObservation I W V ParsedLength} {i}
    (bad : ImproperLengthParameterHandling m i)
    (distinct : ∀ w v p, m.observes i w v p → p.Mismatch → p.field ≠ p.payload) :
    ImproperInconsistentStructuralElementHandling (consistency m) i := by
  obtain ⟨scope, received, wire, outcome, p, produced, interpreted, obs, mismatch, wrong⟩ := bad
  have ids := distinct wire outcome p obs mismatch
  exact ⟨scope, received, wire, outcome, parts p, produced, interpreted, ⟨p, obs, rfl⟩,
    ⟨parts p, fun _ member => ⟨member, trivial⟩, by simpa [parts, consistency] using ids,
      by simp [parts], ⟨wire, outcome, p, obs, rfl⟩, by simpa [consistency, parts, Mismatch] using mismatch⟩, wrong⟩

end CWE.ParsedLength
