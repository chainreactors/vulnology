import Vulnology.CWE.StorageMediumModel

/-! CWE-257 retains the official open interpretation of "recoverable".
Available stored input, the actor's resource bound and exact recovery are
independent approved premises. Authorization, plaintext and a later login or
reuse attack are not prerequisites. No finite search is assumed feasible. -/
namespace CWE

structure StoredPasswordRecovery
    (Occurrence Information Carrier Resource Channel Actor Plan Failure : Type) where
  passwords : StoredPasswords Occurrence Information Carrier Resource Channel
  availableInput : Occurrence → Actor → Carrier → Resource → Plan → Prop
  feasible : Occurrence → Actor → Plan → Prop
  produces : Occurrence → Actor → Plan → Except Failure (Option Information)

/-- The selected plan uses the actual stored carrier/resource of this
occurrence and returns the same password under its declared resource bound. -/
abbrev StoredPasswordRecovery.RecoveryAt
    (m : StoredPasswordRecovery Occurrence Information Carrier Resource Channel Actor Plan Failure)
    (occurrence : Occurrence) (carrier : Carrier) (resource : Resource)
    (actor : Actor) (plan : Plan) : Prop :=
  m.passwords.password (m.passwords.handling.information occurrence) ∧
    m.passwords.handling.Present occurrence carrier (.stored resource) ∧
    m.availableInput occurrence actor carrier resource plan ∧
    m.feasible occurrence actor plan ∧
    m.produces occurrence actor plan = .ok (some (m.passwords.handling.information occurrence))

abbrev RecoverablePasswordStorage
    (m : StoredPasswordRecovery Occurrence Information Carrier Resource Channel Actor Plan Failure)
    (occurrence : Occurrence) : Prop :=
  ∃ carrier resource actor plan, m.RecoveryAt occurrence carrier resource actor plan

theorem noFeasibleStoredRecovery_excludes_recoverablePasswordStorage
    {m : StoredPasswordRecovery Occurrence Information Carrier Resource Channel Actor Plan Failure}
    {occurrence}
    (noRecovery : ∀ carrier resource actor plan,
      m.passwords.handling.Present occurrence carrier (.stored resource) →
      m.availableInput occurrence actor carrier resource plan →
      m.feasible occurrence actor plan →
      m.produces occurrence actor plan ≠ .ok (some (m.passwords.handling.information occurrence))) :
    ¬ RecoverablePasswordStorage m occurrence := by
  rintro ⟨carrier, resource, actor, plan, _, present, available, feasible, produced⟩
  exact noRecovery carrier resource actor plan present available feasible produced

end CWE
