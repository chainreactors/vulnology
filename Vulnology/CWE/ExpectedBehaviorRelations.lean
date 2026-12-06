import Vulnology.CWE.CWE440ExpectedBehaviorViolation
import Vulnology.CWE.CWE115InputMisinterpretation
import Vulnology.CWE.CWE1068DesignConsistency
import Vulnology.Theories.ClaimObservationSpecification

namespace CWE

variable {Context : Type u} {Product : Type v} {Input : Type w} {Meaning : Type x}

/-- The input interpretation's independently intended meanings are used as the
specification of this exact interpretation operation. Security relevance is a
further condition of CWE-115, not part of general specification conformance. -/
def InputInterpretation.specifiedBehavior (m : InputInterpretation Context Product Input Meaning) :
    SpecifiedBehavior.Model Context Product Input Meaning where
  inScope := m.inScope
  specified context product input := ∃ expected, m.intended context product input expected
  performs := m.interprets
  conforms := m.intended

theorem input_misinterpretation_violates_its_meaning_specification
    {m : InputInterpretation Context Product Input Meaning} {context}
    (wrong : MisinterpretationOfInput m context) :
    ExpectedBehaviorViolation m.specifiedBehavior context := by
  rcases wrong with ⟨scope, product, input, actual, expected, performed, intended, contrary, _⟩
  exact ⟨scope, product, input, actual, ⟨expected, intended⟩, performed, contrary⟩

/-- Design contradiction establishes 440 only when the same assertions are
independently accepted as the behavior specification. Neither a catalogue edge
nor the mere existence of design text establishes that premise. -/
theorem documented_design_contradiction_under_same_specification
    {Portion Aspect Value Site : Type} [DecidableEq Portion] [DecidableEq Value]
    (design : DesignConsistency.Design Portion Aspect Value Site)
    (approved : List (ClaimObservation.Claim Portion Aspect Value Site))
    (behavior : ClaimObservation.Behavior Portion Aspect Value)
    (same : approved = design.claims) :
    ExpectedBehaviorViolation (ClaimObservation.specifiedBehavior approved behavior) () ↔
      InconsistencyBetweenImplementationAndDocumentedDesign design behavior := by
  subst approved
  exact ClaimObservation.specification_violation_iff_contradicted _ _

end CWE
