import Vulnology.CWE.CredentialUse
import Vulnology.CWE.PasswordAgingModel

/-! CWE-262 literal core. A modern recommendation about whether periodic
aging is relevant belongs to the independent policy view. -/
namespace CWE

variable {Context : Type u} {Subject : Type v}
  {Credential : Type w} {Period : Type x}

def NotUsingPasswordAging (m : PasswordAging Context Subject Credential Period)
    (context : Context) : Prop :=
  m.PasswordContext context ∧
    ¬ m.mechanismInPlace context (m.subject context) (m.credential context)

theorem mechanismInPlace_excludes_notUsingPasswordAging
    (m : PasswordAging Context Subject Credential Period) (context : Context)
    (present : m.mechanismInPlace context (m.subject context) (m.credential context)) :
    ¬ NotUsingPasswordAging m context := by
  intro missing
  exact missing.2 present

end CWE
