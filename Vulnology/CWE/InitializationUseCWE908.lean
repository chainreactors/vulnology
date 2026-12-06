import Vulnology.CWE.ResourceInitialization
import Vulnology.CWE.InitializationUse

/-! CWE-908, Base, Incomplete. Actual use/access of a known uninitialized
resource. A missing initializer without actual use is not this weakness. -/
namespace CWE

abbrev UseOfUninitializedResource (m : InitializationUse Resource Moment Use) (use : Use) : Prop :=
  ∃ resource moment, m.initialization.history.inScope resource moment ∧
    m.usedUninitialized use resource moment

theorem initializedActualUses_exclude_useOfUninitializedResource
    {m : InitializationUse Resource Moment Use} {use}
    (initialized : ∀ resource moment, m.uses use resource moment →
      m.initialization.state resource moment = some .initialized) :
    ¬ UseOfUninitializedResource m use := by
  rintro ⟨resource, moment, _, actual, uninitialized⟩
  have same := (initialized resource moment actual).symm.trans uninitialized
  cases same

end CWE
