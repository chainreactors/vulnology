import Vulnology.CWE.InputInterpretation

namespace CWE

variable {Context : Type u} {Product : Type v} {Input : Type w} {Meaning : Type x}

/-- An actually interpreted input has an unintended meaning and a security-
relevant difference from an independently intended meaning. Input provenance
need not be hostile; neither another parser nor a downstream action is required.
An absent intended-meaning specification is not evidence of a bad meaning. -/
def MisinterpretationOfInput
    (m : InputInterpretation Context Product Input Meaning) (context : Context) : Prop :=
  m.inScope context ∧ ∃ product input actual expected,
    m.interprets context product input actual ∧ m.intended context product input expected ∧
    ¬ m.intended context product input actual ∧ m.securityDifference context product input actual expected

theorem intended_interpretations_exclude_115
    {m : InputInterpretation Context Product Input Meaning} {context}
    (correct : ∀ product input meaning, m.interprets context product input meaning →
      m.intended context product input meaning) :
    ¬ MisinterpretationOfInput m context := by
  rintro ⟨_, product, input, actual, _, interpreted, _, unintended, _⟩
  exact unintended (correct product input actual interpreted)

theorem security_equivalent_interpretations_exclude_115
    {m : InputInterpretation Context Product Input Meaning} {context}
    (equivalent : ∀ product input actual expected, m.interprets context product input actual →
      m.intended context product input expected → ¬ m.securityDifference context product input actual expected) :
    ¬ MisinterpretationOfInput m context := by
  rintro ⟨_, product, input, actual, expected, interpreted, intended, _, different⟩
  exact equivalent product input actual expected interpreted intended different

end CWE
