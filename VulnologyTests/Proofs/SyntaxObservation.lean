import Vulnology.CWE.SyntaxObservation

namespace VulnologyTests.Proofs.SyntaxObservation

theorem case_1286_observed_syntax_decision : (
open CWE in ∀ {T : Type} (parsed : Option T) (required : Bool) (actual : Option Bool), ImproperSyntaxValidation (SyntaxValidation.observed parsed required actual) () ↔ required = true ∧ actual ≠ some parsed.isSome
) :=
@CWE.SyntaxValidation.observation_iff

end VulnologyTests.Proofs.SyntaxObservation
