import Vulnology.CWE.CredentialUse
import Vulnology.CWE.AuthenticationModel

namespace CWE.PasswordComparison

/-- A token identifies the origin of one value across this occurrence. Two
independently derived values may compare equal while retaining different origins. -/
structure Derivation (Component Token : Type) where
  component : Component
  password : Token
  digest : Token
  deriving DecidableEq

structure Reference (Component Account Token : Type) where
  component : Component
  account : Account
  digest : Token
  deriving DecidableEq

structure Check (Component Account Token : Type) where
  component : Component
  account : Account
  left : Token
  right : Token
  equal : Bool
  purpose : CredentialPurpose
  deriving DecidableEq

inductive Side where | client | verifier deriving DecidableEq

structure Receipt (Component Account Token : Type) where
  client : Component
  verifier : Component
  account : Account
  password : Token
  derivations : List (Derivation Component Token)
  sent : Option (Component × Component × Token)
  reference : Option (Reference Component Account Token)
  compared : Option (Check Component Account Token)

def Receipt.flow (r : Receipt C A T) (side : Side) (d : Derivation C T) :=
  d.password = r.password ∧ match side with
    | .client => d.component = r.client ∧ r.sent = some (r.client,r.verifier,d.digest)
    | .verifier => d.component = r.verifier ∧ r.sent = some (r.client,r.verifier,r.password)

def Receipt.verifies (r : Receipt C A T) (digest : T) :=
  match r.reference, r.compared with
  | some row, some op => row.component = r.verifier ∧ row.account = r.account ∧
      op.component = r.verifier ∧ op.account = r.account ∧ op.purpose = CredentialPurpose.inboundAuthentication ∧
      ((op.left = digest ∧ op.right = row.digest) ∨ (op.right = digest ∧ op.left = row.digest))
  | _, _ => False

def Receipt.pattern (r : Receipt C A T) (side : Side) := r.client ≠ r.verifier ∧
  ∃ d ∈ r.derivations, r.flow side d ∧ r.verifies d.digest

instance [DecidableEq C] [DecidableEq A] [DecidableEq T] (r : Receipt C A T) (side : Side) : Decidable (r.pattern side) := by
  unfold Receipt.pattern
  have flow (d : Derivation C T) : Decidable (r.flow side d) := by cases side <;> unfold Receipt.flow <;> infer_instance
  have check (digest : T) : Decidable (r.verifies digest) := by
    unfold Receipt.verifies
    cases r.reference <;> cases r.compared <;> infer_instance
  infer_instance

end CWE.PasswordComparison

namespace CWE

def UseOfPasswordHashInsteadOfPasswordForAuthentication (r : PasswordComparison.Receipt C A T) := r.pattern .client

namespace PasswordComparison

instance [DecidableEq C] [DecidableEq A] [DecidableEq T] (r : Receipt C A T) :
    Decidable (UseOfPasswordHashInsteadOfPasswordForAuthentication r) := inferInstanceAs (Decidable (r.pattern .client))

theorem verifier_only {r : Receipt C A T}
    (atVerifier : ∀ d ∈ r.derivations, d.component = r.verifier) : ¬ UseOfPasswordHashInsteadOfPasswordForAuthentication r := by
  rintro ⟨separate,d,member,flow,_⟩
  exact separate (flow.2.1.symm.trans (atVerifier d member))

/-- The comparison result is sufficient for the parent only if the enclosing
identity check accepts on it and the evidence fails to prove that same claim. -/
theorem to_1390 {r : Receipt C A T} (a : Authentication S A E) (site : S)
    (bad : UseOfPasswordHashInsteadOfPasswordForAuthentication r)
    (applies : a.SiteApplies site) (claim : a.claimed site = some r.account)
    (positive : ∀ d ∈ r.derivations, r.flow .client d → r.verifies d.digest → a.check site = some true)
    (unsupported : ¬ a.supports site (a.evidence site) r.account) : WeakAuthentication a site := by
  obtain ⟨_,d,member,sent,compared⟩ := bad
  refine weakAuthentication_iff_unsupported_acceptance.mpr ⟨⟨applies,r.account,claim⟩,positive d member sent compared,?_⟩
  rintro ⟨id,same,proved⟩
  exact unsupported ((Option.some.inj (same.symm.trans claim)) ▸ proved)

end PasswordComparison
end CWE
