namespace CWE.CryptographicMethod

/-- Algorithm and protocol identities retain their configurations and versions. -/
inductive Subject (Algorithm Protocol : Type) where
  | algorithm (id : Algorithm) | protocol (id : Protocol)
  deriving DecidableEq, BEq

inductive Status where | broken | risky | acceptable
  deriving DecidableEq, BEq

def Status.adverse : Status → Bool | .acceptable => false | .broken | .risky => true

structure Use (A P Basis : Type) where
  selected : Option (Subject A P)
  applicable : List Basis

structure Review (A P Basis : Type) where
  subject : Subject A P
  basis : Basis
  status : Status

/-- Evidence of a broken or risky method under this exact review basis. -/
abbrev Adverse (reviews : List (Review A P B)) (subject : Subject A P) (basis : B) :=
  ∃ row ∈ reviews, row.subject = subject ∧ row.basis = basis ∧ row.status.adverse = true

end CWE.CryptographicMethod

namespace CWE
open CryptographicMethod

/-- CWE-327: actual use of a cryptographic algorithm or protocol independently
assessed as broken or risky for an applicable context and edition. -/
abbrev UseOfBrokenOrRiskyCryptographicAlgorithm (use : Use A P B) (reviews : List (Review A P B)) :=
  ∃ row ∈ reviews, use.selected = some row.subject ∧ row.basis ∈ use.applicable ∧ row.status.adverse = true

instance [DecidableEq A] [DecidableEq P] [DecidableEq B] (use : Use A P B) (reviews : List (Review A P B)) :
    Decidable (UseOfBrokenOrRiskyCryptographicAlgorithm use reviews) := by
  unfold UseOfBrokenOrRiskyCryptographicAlgorithm
  infer_instance

namespace CryptographicMethod

theorem of_review {use : Use A P B} {reviews : List (Review A P B)} {subject basis}
    (used : use.selected = some subject) (applies : basis ∈ use.applicable)
    (risk : Adverse reviews subject basis) : UseOfBrokenOrRiskyCryptographicAlgorithm use reviews := by
  obtain ⟨row, member, equal, edition, unsafeStatus⟩ := risk
  exact ⟨row, member, equal ▸ used, edition ▸ applies, unsafeStatus⟩

theorem clear (subject : Subject A P) (basis : B) :
    ¬ UseOfBrokenOrRiskyCryptographicAlgorithm ⟨some subject, [basis]⟩ [⟨subject, basis, .acceptable⟩] := by
  rintro ⟨row, member, _, _, bad⟩
  obtain rfl := List.mem_singleton.mp member
  contradiction

end CryptographicMethod
end CWE
