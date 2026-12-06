import Vulnology.CWE.InitializationUseModel

namespace CWE

/-- The same actually used resource is pointer storage and known uninitialized.
An eventual dereference, exploit, crash or attacker influence is not required. -/
abbrev AccessOfUninitializedPointer (m : InitializationUse Resource Moment Use)
    (isPointer : Resource → Prop) (use : Use) : Prop :=
  ∃ resource moment, m.initialization.history.inScope resource moment ∧ isPointer resource ∧
    m.usedUninitialized use resource moment

theorem uninitializedPointerUse_is_same_uninitializedResourceUse
    {m : InitializationUse Resource Moment Use} {isPointer use}
    (actual : AccessOfUninitializedPointer m isPointer use) : UseOfUninitializedResource m use := by
  rcases actual with ⟨resource, moment, scope, _, used⟩
  exact ⟨resource, moment, scope, used⟩

theorem uninitializedResourceUse_with_pointer_identity
    {m : InitializationUse Resource Moment Use} {isPointer use}
    (actual : UseOfUninitializedResource m use)
    (pointer : ∀ resource moment, m.uses use resource moment → isPointer resource) :
    AccessOfUninitializedPointer m isPointer use := by
  rcases actual with ⟨resource, moment, scope, used, missing⟩
  exact ⟨resource, moment, scope, pointer resource moment used, used, missing⟩

theorem initializedActualUses_exclude_uninitializedPointerUse
    {m : InitializationUse Resource Moment Use} {isPointer use}
    (initialized : ∀ resource moment, m.uses use resource moment →
      m.initialization.state resource moment = some .initialized) :
    ¬ AccessOfUninitializedPointer m isPointer use :=
  fun actual => initializedActualUses_exclude_useOfUninitializedResource initialized
    (uninitializedPointerUse_is_same_uninitializedResourceUse actual)

theorem uninitializedPointerUse_with_variable_and_unreliable_result
    {m : InitializationUse Resource Moment Use} {isPointer use}
    (actual : AccessOfUninitializedPointer m isPointer use)
    (variableStorage : ∀ resource, isPointer resource → m.initialization.isVariable resource)
    (unreliable : m.unreliable use) : UseOfUninitializedVariable m use := by
  rcases actual with ⟨resource, moment, scope, pointer, used⟩
  exact ⟨unreliable, resource, moment, scope, variableStorage resource pointer, used⟩

end CWE
