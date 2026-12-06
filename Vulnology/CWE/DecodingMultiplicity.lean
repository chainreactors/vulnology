import Vulnology.CWE.DecodingOccurrencesModel
import Vulnology.CWE.CWE675SingleOperation

namespace CWE.DecodingOccurrences

variable {Occurrence Data Layer Scheme Value : Type}

def operations (m : DecodingOccurrences Occurrence Data Layer Scheme Value)
    (onceOnly : Data → Layer × Scheme → Prop) : OperationContext Data (Layer × Scheme) Occurrence where
  onceOnly := onceOnly
  performs := fun origin operation event =>
    m.decoding.inScope event ∧ m.decoding.Applied event ∧ m.origin event = origin ∧
      (m.layer event, m.scheme event) = operation

theorem doubleDecoding_violates_onceOnly {m : DecodingOccurrences Occurrence Data Layer Scheme Value}
    {origin : Data} {onceOnly : Data → Layer × Scheme → Prop}
    (repeated : DoubleDecodingOfSameData m origin)
    (required : ∀ event, m.decoding.inScope event → m.decoding.Applied event → m.origin event = origin →
      onceOnly origin (m.layer event, m.scheme event)) :
    ∃ operation event, MultipleOperationsInSingleOperationContext (m.operations onceOnly) origin operation event := by
  obtain ⟨first, second, distinct, inFirst, inSecond, ranFirst, ranSecond, fromFirst, fromSecond, layer, scheme⟩ := repeated
  exact ⟨(m.layer first, m.scheme first), first, required first inFirst ranFirst fromFirst,
    ⟨inFirst, ranFirst, fromFirst, rfl⟩, second, Ne.symm distinct,
    inSecond, ranSecond, fromSecond, Prod.ext layer.symm scheme.symm⟩

theorem repeatedOperation_requires_doubleDecoding {m : DecodingOccurrences Occurrence Data Layer Scheme Value}
    {onceOnly : Data → Layer × Scheme → Prop} {origin operation event}
    (violation : MultipleOperationsInSingleOperationContext (m.operations onceOnly) origin operation event) :
    DoubleDecodingOfSameData m origin := by
  obtain ⟨_, ⟨inScope, applied, source, identity⟩, other, distinct, otherScope, otherApplied, otherSource, otherIdentity⟩ := violation
  have same := identity.trans otherIdentity.symm
  exact ⟨event, other, Ne.symm distinct, inScope, otherScope, applied, otherApplied,
    source, otherSource, congrArg Prod.fst same, congrArg Prod.snd same⟩

end CWE.DecodingOccurrences
