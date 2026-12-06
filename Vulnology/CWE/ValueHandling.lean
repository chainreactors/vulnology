import Vulnology.CWE.HandlingObservation
import Vulnology.CWE.OccurrenceBounds
import Vulnology.CWE.ParameterValues

/-! Grammar expectations and support constraints for the values of each
actual named parameter. Shared value observations carry no handling policy. -/
namespace CWE

structure ValueHandling (Input : Type u) (Wire : Type v) (Meaning : Type w) (Value : Type z) where
  observed : HandlingObservation Input Wire Meaning (List (ParameterValues Value))
  nameDefined : Input → Nat → Prop
  rule : Input → Nat → OccurrenceBounds
  supported : Input → Nat → Value → Prop

abbrev ValueHandling.Missing (m : ValueHandling Input Wire Meaning Value)
    (input : Input) (groups : List (ParameterValues Value)) : Prop :=
  ∃ group ∈ groups, m.nameDefined input group.parameter.slot ∧
    (m.rule input group.parameter.slot).Missing group.supplied

abbrev ValueHandling.Extra (m : ValueHandling Input Wire Meaning Value)
    (input : Input) (groups : List (ParameterValues Value)) : Prop :=
  ∃ group ∈ groups, m.nameDefined input group.parameter.slot ∧
    (m.rule input group.parameter.slot).Additional group.occurrences

abbrev ValueHandling.Undefined (m : ValueHandling Input Wire Meaning Value)
    (input : Input) (groups : List (ParameterValues Value)) : Prop :=
  ∃ group ∈ groups, m.nameDefined input group.parameter.slot ∧ ∃ value ∈ group.values,
    ∃ data, value.presence = .data data ∧ ¬ m.supported input group.parameter.slot data

abbrev ValueHandling.Defect (m : ValueHandling Input Wire Meaning Value)
    (input : Input) (groups : List (ParameterValues Value)) : Prop :=
  m.Missing input groups ∨ m.Extra input groups ∨ m.Undefined input groups

end CWE
