import Vulnology.CWE.CredentialLifetimeModel
import Vulnology.CWE.AuthorizationRules

namespace VulnologyTests.Proofs.CredentialLifetimeModel__AuthorizationRules

theorem case_1472_to_284_configured_access_at_the_approved_expiry : (
open CWE in ∀ {O C : Type} (m : CredentialLifetime O C Nat) (access : AccessControl (C × Nat))
    (issued limit : C → Nat) o,
  (∀ c p, m.tooLong o c p → limit c < p) →
  (∀ c, m.inScope o → (m.generates o c ∨ m.relies o c) → access.inScope (c, issued c + limit c)) →
  (∀ c t, access.intended (c,t) → t < issued c + limit c) →
  (∀ c t, (m.generates o c ∨ m.relies o c) → issued c ≤ t →
    (match m.period o c with | none => True | some p => t < issued c + p) → access.specified (c,t)) →
  GenerationOfCredentialWithLongExpiration m o → ∃ c, ImproperAccessControl access (c, issued c + limit c)
) :=
by
  intro O C m access issued limit o exceeds scope intended grant
  rintro ⟨inScope, c, active, violation⟩
  refine ⟨c, Or.inl ⟨scope c inScope active, fun allowed => Nat.lt_irrefl _ (intended c _ allowed), ?_⟩⟩
  apply grant c _ active (Nat.le_add_right _ _)
  rcases violation with never | ⟨p, recorded, excessive⟩
  · rw [never]
    trivial
  · rw [recorded]
    exact Nat.add_lt_add_left (exceeds c p excessive) (issued c)

end VulnologyTests.Proofs.CredentialLifetimeModel__AuthorizationRules
