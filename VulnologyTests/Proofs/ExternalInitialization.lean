import Vulnology.CWE.ExternalInitialization

namespace VulnologyTests.Proofs.ExternalInitialization

theorem case_454_origin_protected : (
∀ {R O A V : Type} (p : CWE.InitializationTrust R O A) (e : CWE.AppliedSetting R O V), (∀ (a : A), p.untrusted a → ¬ p.canModify a e.origin) → ¬ CWE.ExternalInitializationOfTrustedVariablesOrDataStores p e
) :=
@CWE.InitializationTrust.protected_origin

end VulnologyTests.Proofs.ExternalInitialization
