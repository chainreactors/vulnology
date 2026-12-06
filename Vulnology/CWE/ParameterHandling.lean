import Vulnology.CWE.HandlingObservation
import Vulnology.CWE.OccurrenceBounds

/-! Counts and support of parameter/field/argument names are distinct from
counts and support of their values. Slot attribution and physical occurrence
positions belong to the actual approved parser assessment. -/
namespace CWE

structure ParameterHandling (Input : Type u) (Wire : Type v) (Meaning : Type w) where
  observed : HandlingObservation Input Wire Meaning (List SyntaxOccurrence)
  rule : Input → OccurrenceBounds

abbrev ParameterHandling.Missing (m : ParameterHandling Input Wire Meaning)
    (input : Input) (parameters : List SyntaxOccurrence) : Prop :=
  (m.rule input).Missing parameters

abbrev ParameterHandling.Extra (m : ParameterHandling Input Wire Meaning)
    (input : Input) (parameters : List SyntaxOccurrence) : Prop :=
  (m.rule input).Excess parameters

abbrev ParameterHandling.Undefined (m : ParameterHandling Input Wire Meaning)
    (input : Input) (parameters : List SyntaxOccurrence) : Prop :=
  (m.rule input).Forbidden parameters

abbrev ParameterHandling.Defect (m : ParameterHandling Input Wire Meaning)
    (input : Input) (parameters : List SyntaxOccurrence) : Prop :=
  m.Missing input parameters ∨ m.Extra input parameters ∨ m.Undefined input parameters

end CWE
