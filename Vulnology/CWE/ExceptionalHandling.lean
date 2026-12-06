import Vulnology.CWE.ExceptionalCondition

/-! Actual handling, with `none` recording a known absence of action. No
`responded` witness means missing evidence, not evidence of no action. Approved
handling may intentionally ignore some conditions or allow multiple responses. -/
namespace CWE

structure ExceptionalConditionHandling (Site : Type u) (Condition : Type v) (Response : Type w)
    extends ExceptionalConditions Site Condition where
  responded : Site → Condition → Option Response → Prop
  intended : Site → Condition → Option Response → Prop

structure ExceptionalConditionManagement (Site : Type u) (Condition : Type v) (Response : Type w) where
  handling : ExceptionalConditionHandling Site Condition Response
  anticipated : Site → Condition → Prop

abbrev ExceptionalConditionManagement.Prepared
    (m : ExceptionalConditionManagement Site Condition Response) (site : Site) (condition : Condition) : Prop :=
  m.anticipated site condition ∧ (m.handling.holds site condition →
    ∀ response, m.handling.responded site condition response → m.handling.intended site condition response)

structure DetectedErrorHandling (Site : Type u) (Condition : Type v) (Response : Type w) where
  handling : ExceptionalConditionHandling Site Condition Response
  isError : Site → Condition → Prop
  detected : Site → Condition → Prop

end CWE
