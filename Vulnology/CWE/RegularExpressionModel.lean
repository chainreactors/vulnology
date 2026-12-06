import Vulnology.CWE.RegularExpressionMatching

namespace CWE

structure RegularExpressionRestriction (Occurrence : Type u) (Pattern : Type v) (Input : Type w) where
  matching : RegularExpressionMatching Occurrence Pattern Input
  consume : Occurrence → Bool → Option Bool
  restricted : Occurrence → Bool → Bool → Prop
  allowed : Occurrence → Input → Prop

/-! The actual match is consumed by one fixed restriction continuation and
permits a disallowed value. Replacing only the match must be capable of causing
rejection, excluding an unrelated constant gate. Match accuracy against another
language is not an extra premise. Positive and negative matches are supported. -/
def PermissiveRegularExpression
    (m : RegularExpressionRestriction Occurrence Pattern Input) (occurrence : Occurrence) : Prop :=
  ∃ matched, m.matching.Performed occurrence (some matched) ∧
    m.restricted occurrence matched true ∧ m.consume occurrence matched = some true ∧
    ¬ m.allowed occurrence (m.matching.input occurrence) ∧
    ∃ corrected, m.consume occurrence corrected = some false

theorem permissiveRegularExpression_implies_incorrect
    {m : RegularExpressionRestriction Occurrence Pattern Input} {occurrence}
    (aligned : ∀ matched,
      Decision.Agrees (m.matching.expectedMatch occurrence (m.matching.input occurrence)) matched →
      (m.consume occurrence matched = some true ↔ m.allowed occurrence (m.matching.input occurrence)))
    (bad : PermissiveRegularExpression m occurrence) :
    IncorrectRegularExpression m.matching occurrence := by
  rcases bad with ⟨matched,actual,_,accepted,disallowed,_⟩
  refine ⟨some matched,actual,?_⟩
  rintro ⟨other,same,correct⟩
  cases Option.some.inj same
  exact disallowed ((aligned matched correct).mp accepted)

theorem unusedRegularExpression_excludes_permissive
    {m : RegularExpressionRestriction Occurrence Pattern Input} {occurrence}
    (unused : ∀ matched accepted, ¬ m.restricted occurrence matched accepted) :
    ¬ PermissiveRegularExpression m occurrence := by
  rintro ⟨matched,_,used,_,_,_⟩
  exact unused matched true used

end CWE
