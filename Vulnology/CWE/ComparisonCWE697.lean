import Vulnology.CWE.Comparison

/-! CWE-697, Pillar. A complete approved comparison contract includes both
the intended result and any required comparison factors. Structural defects
can therefore persist even when this particular output accidentally agrees.
No later consumption or completed exploit is an additional premise. -/
namespace CWE

abbrev IncorrectComparison (m : Comparison Occurrence Entity Result) (occurrence : Occurrence) : Prop :=
  m.securityRelevant occurrence ∧ ∃ result, m.Performed occurrence result ∧
    ¬ m.correct occurrence (m.left occurrence) (m.right occurrence) result

theorem completeComparisons_exclude_incorrectComparison
    {m : Comparison Occurrence Entity Result} {occurrence}
    (correct : ∀ result, m.Performed occurrence result →
      m.correct occurrence (m.left occurrence) (m.right occurrence) result) :
    ¬ IncorrectComparison m occurrence := by
  rintro ⟨_, result, performed, incorrect⟩
  exact incorrect (correct result performed)

end CWE
