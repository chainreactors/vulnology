import Vulnology.CWE.CredentialUse
import Vulnology.CWE.CWE262PasswordAgingAbsent

/-! CWE-263 literal core. Official mapping usage remains Discouraged
(Potential Deprecation), while the official status remains Draft. An actual
period is judged too long by a separately approved contextual interpretation;
there is no universal duration or implicit modern rotation recommendation. -/
namespace CWE

variable {Context : Type u} {Subject : Type v}
  {Credential : Type w} {Period : Type x}

def LongPasswordAgingExpiration (m : PasswordAging Context Subject Credential Period)
    (context : Context) : Prop :=
  m.PasswordContext context ∧
    m.mechanismInPlace context (m.subject context) (m.credential context) ∧
    ∃ period, m.actualPeriod context (m.subject context) (m.credential context) period ∧
      m.tooLong context (m.subject context) (m.credential context) period

theorem no_actual_period_tooLong_excludes_longPasswordAgingExpiration
    (m : PasswordAging Context Subject Credential Period) (context : Context)
    (bounded : ∀ period,
      m.actualPeriod context (m.subject context) (m.credential context) period →
      ¬ m.tooLong context (m.subject context) (m.credential context) period) :
    ¬ LongPasswordAgingExpiration m context := by
  rintro ⟨_, _, period, actual, excessive⟩
  exact bounded period actual excessive

theorem missing_and_long_passwordAging_disjoint_at_same_context
    (m : PasswordAging Context Subject Credential Period) (context : Context) :
    ¬ (NotUsingPasswordAging m context ∧ LongPasswordAgingExpiration m context) := by
  rintro ⟨missing, excessive⟩
  exact missing.2 excessive.2.1

end CWE
