import Vulnology.Mod.ParameterHandling
import Vulnology.CWE.HandlingProjection

/-! A concrete argument-pop effect, distinct from a generic missing parameter.
Count actual supplied argument positions, including duplicate evidence only
once; the expected count may depend on input (e.g. variadic calls). Requested
pops describe an actual execution effect, including exhausting the stack. -/
namespace CWE

structure ParameterPopObservation where
  parameters : List SyntaxOccurrence
  requested : Nat
  deriving DecidableEq

def ParameterPopObservation.supplied (observation : ParameterPopObservation) : Nat :=
  (observation.parameters.map SyntaxOccurrence.position).eraseDups.length

structure MissingParameterPop (Input : Type u) (Wire : Type v) (Meaning : Type w) where
  observed : HandlingObservation Input Wire Meaning ParameterPopObservation
  rule : Input → OccurrenceBounds
  expected : Input → Nat

abbrev MissingParameterPop.Defect (m : MissingParameterPop Input Wire Meaning)
    (input : Input) (observation : ParameterPopObservation) : Prop :=
  (m.rule input).Missing observation.parameters ∧
    observation.supplied < m.expected input ∧ observation.requested = m.expected input

def MissingParameterPop.parameters (m : MissingParameterPop Input Wire Meaning) :
    ParameterHandling Input Wire Meaning where
  observed := m.observed.project ParameterPopObservation.parameters
  rule := m.rule

end CWE
