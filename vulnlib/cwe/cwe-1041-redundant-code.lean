namespace CWE.RedundantCode

/-- The fragment is already selected within its containing invokable. Tokens
retain their order and spelling under the language's source comparison. -/
structure Fragment (Callable Token : Type) where
  callable : Callable
  code : List Token

end CWE.RedundantCode

namespace CWE

open RedundantCode

def UseOfRedundantCode {Callable Token : Type}
    (left right : Fragment Callable Token) : Prop :=
  left.callable ≠ right.callable ∧ left.code ≠ [] ∧ left.code = right.code

instance {Callable Token : Type} [DecidableEq Callable] [DecidableEq Token]
    (left right : Fragment Callable Token) : Decidable (UseOfRedundantCode left right) := by
  unfold UseOfRedundantCode
  infer_instance

end CWE
