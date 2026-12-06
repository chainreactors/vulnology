import Vulnology.CWE.CWE112MissingXmlValidation

namespace VulnologyTests.Proofs.CWE112MissingXmlValidation

theorem case_112_designated_schema_implies_1286 : (
open CWE in ∀ {I O S T : Type} (x : XMLIntake I O S) (i : I) (parse : I → Option T), MissingXMLValidation x i → ImproperSyntaxValidation (x.schemaSyntax parse) i
) :=
fun {_ _ _ _} _ _ parse missing => CWE.missingXMLValidation_implies_syntax missing parse

theorem case_112_designated_property_implies_20 : (
open CWE in ∀ {I O S T : Type} (x : XMLIntake I O S) (i : I) (parse : I → Option T), MissingXMLValidation x i → ImproperInputValidation (x.schemaSyntax parse).validation i
) :=
fun {_ _ _ _} _ _ parse missing => CWE.missingXMLValidation_implies_input missing parse

theorem case_112_other_check_can_agree : (
open CWE in ∃ (x : XMLIntake Unit Unit Unit) (other : SyntaxValidation Unit Unit), MissingXMLValidation x () ∧ ¬ ImproperSyntaxValidation other () ∧ ¬ ImproperInputValidation other.validation ()
) :=
CWE.missingXMLValidation_with_correct_other_check

end VulnologyTests.Proofs.CWE112MissingXmlValidation
