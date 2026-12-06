/-! Credential lifetime policy is independent of checking expiration on an
incoming request. The same occurrence must actually generate or rely on the
same credential. `none` is a known absence of expiration, never missing
evidence. Finite periods and their approved upper policy remain generic. -/
namespace CWE

structure CredentialLifetime (Occurrence : Type u) (Credential : Type v) (Period : Type w) where
  inScope : Occurrence → Prop
  generates : Occurrence → Credential → Prop
  relies : Occurrence → Credential → Prop
  period : Occurrence → Credential → Option Period
  tooLong : Occurrence → Credential → Period → Prop

/-- CWE-1472, Base, Incomplete. The published description covers both actual
generation and actual reliance, and both known non-expiration and an actual
finite period that exceeds the intended policy. It needs no current expiry,
attacker, successful login, or omitted expiration inspection. -/
def GenerationOfCredentialWithLongExpiration
    (m : CredentialLifetime Occurrence Credential Period) (occurrence : Occurrence) : Prop :=
  m.inScope occurrence ∧ ∃ credential,
    (m.generates occurrence credential ∨ m.relies occurrence credential) ∧
    (m.period occurrence credential = none ∨
      ∃ period, m.period occurrence credential = some period ∧ m.tooLong occurrence credential period)

theorem boundedCredentialLifetimes_exclude_1472
    {m : CredentialLifetime Occurrence Credential Period} {occurrence}
    (bounded : ∀ credential, m.generates occurrence credential ∨ m.relies occurrence credential →
      ∃ period, m.period occurrence credential = some period ∧ ¬ m.tooLong occurrence credential period) :
    ¬ GenerationOfCredentialWithLongExpiration m occurrence := by
  rintro ⟨_, credential, active, expired⟩
  rcases bounded credential active with ⟨period, actual, valid⟩
  rcases expired with absent | ⟨other, observed, excessive⟩
  · rw [actual] at absent
    cases absent
  · have same : period = other := Option.some.inj (actual.symm.trans observed)
    exact valid (same.symm ▸ excessive)

theorem noCredentialGenerationOrReliance_excludes_1472
    {m : CredentialLifetime Occurrence Credential Period} {occurrence}
    (inactive : ∀ credential, ¬ m.generates occurrence credential ∧ ¬ m.relies occurrence credential) :
    ¬ GenerationOfCredentialWithLongExpiration m occurrence := by
  rintro ⟨_, credential, active, _⟩
  exact active.elim (inactive credential).1 (inactive credential).2

end CWE
