import Vulnology.CWE.ResourceInitialization
import Vulnology.CWE.InitializationUseCWE908

/-! CWE-457, Variant, Draft. A real uninitialized-variable use with an
unpredictable or unintended result. Unlike missing critical initialization,
the use definition does not add an unsupported critical-variable condition. -/
namespace CWE

abbrev UseOfUninitializedVariable (m : InitializationUse Resource Moment Use) (use : Use) : Prop :=
  m.unreliable use ∧ ∃ resource moment,
    m.initialization.history.inScope resource moment ∧ m.initialization.isVariable resource ∧
    m.usedUninitialized use resource moment

theorem uninitializedVariableUse_is_same_uninitializedResourceUse
    {m : InitializationUse Resource Moment Use} {use}
    (actual : UseOfUninitializedVariable m use) : UseOfUninitializedResource m use := by
  rcases actual with ⟨_, resource, moment, scope, _, used, uninitialized⟩
  exact ⟨resource, moment, scope, used, uninitialized⟩

end CWE
