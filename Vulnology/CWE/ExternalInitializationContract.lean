import Vulnology.CWE.ExternalInitialization
import Vulnology.CWE.InitializationAttemptModel

namespace CWE.InitializationTrust

theorem incorrect_attempt (p : InitializationTrust R O A) (e : AppliedSetting R O V)
    (m : InitializationAttempt R T X) (x : X) (t : T)
    (scope : m.initialization.history.inScope e.resource t) (attempt : m.attempts x e.resource t)
    (contract : ∀ actor, p.untrusted actor → p.canModify actor e.origin → m.violatesContract x)
    (bad : ExternalInitializationOfTrustedVariablesOrDataStores p e) : IncorrectResourceInitialization m x := by
  obtain ⟨_, _, _, actor, untrusted, writable⟩ := bad
  exact ⟨contract actor untrusted writable, e.resource, t, scope, attempt⟩

/-- An actual assignment can meet its value-only attempt contract even
when an untrusted actor can change the initialized input. -/
theorem value_only_attempt (e : AppliedSetting Unit Unit Nat) (expected : Nat)
    (m : InitializationAttempt Unit T X) (x : X) (t : T)
    (init : e.operation = .initialize) (scope : m.initialization.history.inScope e.resource t)
    (ran : m.attempts x e.resource t) (valueOnly : m.violatesContract x ↔ e.value ≠ expected)
    (equal : e.value = expected) :
    ∃ p : InitializationTrust Unit Unit Unit, ExternalInitializationOfTrustedVariablesOrDataStores p e ∧
      m.initialization.history.inScope e.resource t ∧ m.attempts x e.resource t ∧ ¬ IncorrectResourceInitialization m x :=
  ⟨⟨fun _ => True, fun _ => True, fun _ => True, fun _ _ => True⟩,
    ⟨init, trivial, trivial, (), trivial, trivial⟩, scope, ran,
    approvedInitializationAttempts_exclude_incorrectInitialization (fun bad => (valueOnly.mp bad) equal)⟩

end CWE.InitializationTrust
