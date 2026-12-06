import Vulnology.CWE.EncodedInputNames

namespace VulnologyTests.Proofs.EncodedInputNames

theorem case_173_no_name_based_use : (
open CWE CWE.EncodedInput in ∀ {R S D B C N T I E : Type} {encoding : Model R S D B} {request : R}, ImproperHandlingOfAlternateEncoding encoding request → ∀ {names : AuthenticationNames C N T I E} {context : C}, ¬ names.nameBased context → ImproperHandlingOfAlternateEncoding encoding request ∧ ¬ ImproperAlternateNameAuthentication names context
) :=
by intro R S D B C N T I E encoding request bad names context noUse; exact CWE.EncodedInput.alternate_without_name_use bad noUse

end VulnologyTests.Proofs.EncodedInputNames
