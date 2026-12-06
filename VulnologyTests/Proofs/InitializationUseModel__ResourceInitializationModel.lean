import Vulnology.CWE.InitializationUseModel
import Vulnology.CWE.ResourceInitializationModel

namespace VulnologyTests.Proofs.InitializationUseModel__ResourceInitializationModel

theorem case_908_to_665_use_requires_initialization_of_the_same_resource : (
open CWE in ∀ {R T U : Type} (m : InitializationUse R T U) use,
  (∀ r t, m.uses use r t → m.initialization.due r t) →
  (∀ r t, m.uses use r t → m.initialization.state r t = some .uninitialized → m.initialization.violatesContract r t) →
  UseOfUninitializedResource m use →
    ∃ r t, m.usedUninitialized use r t ∧ ImproperInitialization m.initialization r t
) :=
by
  intro R T U m use due requiredState
  rintro ⟨r, t, scope, actual, uninitialized⟩
  exact ⟨r, t, ⟨actual, uninitialized⟩, scope, due r t actual, requiredState r t actual uninitialized⟩

end VulnologyTests.Proofs.InitializationUseModel__ResourceInitializationModel
