import Vulnology.CWE.DecisionInput

/-! CWE-302, Base. A key authentication input is trusted as immutable even
though an attacker can supply a changed value. Effective use, immutability
assumption and attacker capability are separate obligations. The definition
records the defective trust assumption without inventing a successful bypass. -/
namespace CWE

structure AssumedImmutableAuthentication (Site : Type u) (Field : Type v) (Value : Type w) where
  input : DecisionInput Site Field Value
  authenticates : Site → Prop
  assumedImmutable : Site → Field → Prop

abbrev AssumedImmutableAuthenticationData
    (m : AssumedImmutableAuthentication Site Field Value) (site : Site) : Prop :=
  m.input.Applies site ∧ m.authenticates site ∧ ∃ field,
    m.assumedImmutable site field ∧ m.input.Depends site field ∧ m.input.AttackerControls site field

theorem independentlyVerifiedInput_excludes_assumedImmutableAuthentication
    {m : AssumedImmutableAuthentication Site Field Value} {site}
    (independent : ∀ field, m.assumedImmutable site field → ¬ m.input.Depends site field) :
    ¬ AssumedImmutableAuthenticationData m site := by
  rintro ⟨_, _, field, trusted, dependent, _⟩
  exact independent field trusted dependent

theorem genuinelyImmutableInput_excludes_assumedImmutableAuthentication
    {m : AssumedImmutableAuthentication Site Field Value} {site}
    (fixed : ∀ field, m.assumedImmutable site field → ¬ m.input.AttackerControls site field) :
    ¬ AssumedImmutableAuthenticationData m site := by
  rintro ⟨_, _, field, trusted, _, controlled⟩
  exact fixed field trusted controlled

end CWE
