import Vulnology.CWE.ResourceInitialization
import Vulnology.CWE.ResourceInitializationCWE665

/-! CWE-909, Class, Incomplete. A critical resource lacks initialization at
an independently approved boundary. Actual use or an exploit is unnecessary. -/
namespace CWE

abbrev MissingResourceInitialization (m : ResourceInitialization Resource Moment)
    (resource : Resource) (moment : Moment) : Prop :=
  m.history.inScope resource moment ∧ m.critical resource ∧ m.due resource moment ∧
    m.state resource moment = some .uninitialized

theorem missingInitialization_implies_improper_when_contract_requires_initialization
    {m : ResourceInitialization Resource Moment} {resource moment}
    (missing : MissingResourceInitialization m resource moment)
    (required : m.state resource moment = some .uninitialized → m.violatesContract resource moment) :
    ImproperInitialization m resource moment :=
  ⟨missing.1, missing.2.2.1, required missing.2.2.2⟩

end CWE
