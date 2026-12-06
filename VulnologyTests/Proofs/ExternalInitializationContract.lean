import Vulnology.CWE.ExternalInitializationContract

namespace VulnologyTests.Proofs.ExternalInitializationContract

theorem case_454_provenance_contract : (
∀ {R O A V : Type} {T : Type} {X : Type} (p : CWE.InitializationTrust R O A) (e : CWE.AppliedSetting R O V) (m : CWE.InitializationAttempt R T X) (x : X) (t : T), m.initialization.history.inScope e.resource t → m.attempts x e.resource t → (∀ (actor : A), p.untrusted actor → p.canModify actor e.origin → m.violatesContract x) → CWE.ExternalInitializationOfTrustedVariablesOrDataStores p e → CWE.IncorrectResourceInitialization m x
) :=
@CWE.InitializationTrust.incorrect_attempt

theorem case_454_value_only_contract : (
∀ {T : Type} {X : Type} (e : CWE.AppliedSetting Unit Unit Nat) (expected : Nat) (m : CWE.InitializationAttempt Unit T X) (x : X) (t : T), e.operation = CWE.SettingOperation.initialize → m.initialization.history.inScope e.resource t → m.attempts x e.resource t → (m.violatesContract x ↔ e.value ≠ expected) → e.value = expected → ∃ p : CWE.InitializationTrust Unit Unit Unit, CWE.ExternalInitializationOfTrustedVariablesOrDataStores p e ∧ m.initialization.history.inScope e.resource t ∧ m.attempts x e.resource t ∧ ¬ CWE.IncorrectResourceInitialization m x
) :=
@CWE.InitializationTrust.value_only_attempt

end VulnologyTests.Proofs.ExternalInitializationContract
