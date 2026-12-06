/-! Applied operators and independently approved intent. Operator roles describe
semantics, not token spelling; a language may assign different roles to tokens.
Security-relevant logic changes are additional obligations for CWE-480. -/
namespace CWE

inductive OperatorRole where
  | assignment | comparison | other
  deriving DecidableEq

structure OperatorApplication (Occurrence : Type u) (Operator : Type v)
    (OperandContext : Type w) (Result : Type x) where
  inScope : Occurrence → Prop
  applied : Occurrence → Operator → OperandContext → Result → Prop
  intended : Occurrence → OperandContext → Operator → Prop
  intentUnique : ∀ occurrence context left right, intended occurrence context left →
    intended occurrence context right → left = right
  role : Operator → OperatorRole

structure OperatorLogic (Occurrence : Type u) (Operator : Type v)
    (OperandContext : Type w) (Result : Type x) extends
    OperatorApplication Occurrence Operator OperandContext Result where
  accidental : Occurrence → Prop
  securityRelevant : Occurrence → Prop
  changesLogic : Occurrence → OperandContext → Operator → Operator → Prop

end CWE
