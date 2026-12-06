import Vulnology.CWE.CWE1284QuantityValidation
import Vulnology.CWE.CWE1285IndexValidation
import Vulnology.CWE.CWE1286SyntaxValidation
import Vulnology.CWE.CWE1287TypeValidation
import Vulnology.CWE.CWE1288ConsistencyValidation
import Vulnology.CWE.CWE1289EquivalenceValidation
import Vulnology.CWE.NeutralizationModel

/-! Composition of independently defined validation and message boundaries.
The same input must be checked and used; the actual gate and sufficiency of the
validated property are separate obligations, not inferred from CWE taxonomy. -/
namespace CWE

theorem validatedBoundary_excludes_improperNeutralization
    (validation : InputValidation Input) (boundary : MessageFlow Input Wire Meaning)
    (scope : ∀ input, boundary.inScope input → validation.Applies input)
    (checks : ∀ input, validation.Applies input → validation.Correct input)
    (gate : ∀ input wire, boundary.produced input wire →
      validation.site.check input = some true)
    (sufficient : ∀ input wire outcome, validation.property input →
      boundary.produced input wire → boundary.interpret wire outcome →
        boundary.SafeResult input outcome)
    (input : Input) : ¬ ImproperNeutralization boundary input := by
  apply safeBoundary_excludes_improperNeutralization
  intro current wire outcome inScope produced interpreted
  have correct := checks current (scope current inScope)
  have property := Decision.accepted_implies_property correct (gate current wire produced)
  exact sufficient current wire outcome property produced interpreted

end CWE
