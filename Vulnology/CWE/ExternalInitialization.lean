import Vulnology.CWE.AppliedSetting

namespace CWE

structure InitializationTrust (Resource Origin Actor : Type) where
  internalState : Resource → Prop
  critical : Resource → Prop
  untrusted : Actor → Prop
  canModify : Actor → Origin → Prop

/-- The target is a critical internal variable or data store. An actor need
only have write capability over the input used for the initialization. -/
def ExternalInitializationOfTrustedVariablesOrDataStores
    (p : InitializationTrust R O A) (e : AppliedSetting R O V) : Prop :=
  e.operation = .initialize ∧ p.internalState e.resource ∧ p.critical e.resource ∧
    ∃ actor, p.untrusted actor ∧ p.canModify actor e.origin

theorem InitializationTrust.protected_origin (p : InitializationTrust R O A) (e : AppliedSetting R O V)
    (protectedInput : ∀ a, p.untrusted a → ¬ p.canModify a e.origin) :
    ¬ ExternalInitializationOfTrustedVariablesOrDataStores p e := by
  rintro ⟨_, _, _, a, untrusted, writable⟩
  exact protectedInput a untrusted writable

end CWE
