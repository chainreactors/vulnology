import Vulnology.CWE.DecisionInput

/-! CWE-293, Variant, Draft. A mutable HTTP Referer field is relied on for
an authentication or message-integrity decision. Reading/logging a header
without affecting that decision does not establish this weakness. -/
namespace CWE

structure RefererAuthentication (Site : Type u) (Field : Type v) (Value : Type w) where
  input : DecisionInput Site Field Value
  authenticates : Site → Prop
  checksMessageIntegrity : Site → Prop
  isReferer : Field → Prop

abbrev RefererFieldAuthentication (m : RefererAuthentication Site Field Value) (site : Site) : Prop :=
  m.input.Applies site ∧ (m.authenticates site ∨ m.checksMessageIntegrity site) ∧
    ∃ field, m.isReferer field ∧ m.input.Depends site field ∧ m.input.AttackerControls site field

theorem independentReferer_excludes_refererAuthentication
    {m : RefererAuthentication Site Field Value} {site}
    (independent : ∀ field, m.isReferer field → ¬ m.input.Depends site field) :
    ¬ RefererFieldAuthentication m site := by
  rintro ⟨_, _, field, header, dependent, _⟩
  exact independent field header dependent

theorem immutableReferer_excludes_refererAuthentication
    {m : RefererAuthentication Site Field Value} {site}
    (fixed : ∀ field, m.isReferer field → ¬ m.input.AttackerControls site field) :
    ¬ RefererFieldAuthentication m site := by
  rintro ⟨_, _, field, header, _, controlled⟩
  exact fixed field header controlled

end CWE
