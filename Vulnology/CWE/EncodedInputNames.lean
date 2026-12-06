import Vulnology.CWE.EncodedInput
import Vulnology.CWE.AuthenticationNameModel

namespace CWE.EncodedInput

/-- The CanPrecede edge to CWE-289 requires independent evidence of name-based
authentication. A display label can be handled incorrectly without such a use. -/
theorem alternate_without_name_use {encoding : Model R S D B} {request : R}
    (child : ImproperHandlingOfAlternateEncoding encoding request)
    {names : AuthenticationNames C N T I E} {context : C} (noUse : ¬ names.nameBased context) :
    ImproperHandlingOfAlternateEncoding encoding request ∧ ¬ ImproperAlternateNameAuthentication names context :=
  ⟨child,fun bad => noUse bad.1⟩

end CWE.EncodedInput
