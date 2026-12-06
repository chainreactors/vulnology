import Vulnology.CWE.CredentialUse

/-! Literal password-aging configuration semantics. The host supplies one
actual password-management context and binds the same subject and credential
incarnation throughout. No login, current age, strength, storage or periodic-
rotation recommendation is a premise. Period and "too long" remain generic. -/
namespace CWE

structure PasswordAging (Context : Type u) (Subject : Type v)
    (Credential : Type w) (Period : Type x) where
  inScope : Context → Prop
  subject : Context → Subject
  credential : Context → Credential
  kind : Credential → CredentialKind
  mechanismInPlace : Context → Subject → Credential → Prop
  actualPeriod : Context → Subject → Credential → Period → Prop
  tooLong : Context → Subject → Credential → Period → Prop

variable {Context : Type u} {Subject : Type v}
  {Credential : Type w} {Period : Type x}

abbrev PasswordAging.PasswordContext
    (m : PasswordAging Context Subject Credential Period) (context : Context) : Prop :=
  m.inScope context ∧ m.kind (m.credential context) = .password

end CWE
