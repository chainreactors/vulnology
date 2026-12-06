import Vulnology.CWE.ResourceInitialization
import Vulnology.CWE.ResourceInitializationCWE909

/-! CWE-456, Variant, Draft. Missing initialization of a critical variable.
Automatic physical defaults do not establish the product's initialization
obligation; an explicitly approved automatic initializer can satisfy it. -/
namespace CWE

abbrev MissingVariableInitialization (m : ResourceInitialization Resource Moment)
    (resource : Resource) (moment : Moment) : Prop :=
  m.isVariable resource ∧ MissingResourceInitialization m resource moment

theorem missingVariableInitialization_is_same_missingResourceInitialization
    {m : ResourceInitialization Resource Moment} {resource moment}
    (missing : MissingVariableInitialization m resource moment) :
    MissingResourceInitialization m resource moment := missing.2

end CWE
