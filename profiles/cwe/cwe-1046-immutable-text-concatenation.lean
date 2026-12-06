namespace CWE

/-- Describes how a selected expression supplies its text result. A literal
and a returned existing value have no concatenation at this expression. -/
inductive TextOperation where
  | concatenate | literal | reuse | other
  deriving DecidableEq

structure TextConstruction where
  operation : TextOperation
  immutableResult : Bool
  deriving DecidableEq

def CreationOfImmutableTextUsingConcatenation (e : TextConstruction) : Prop :=
  e.operation = .concatenate ∧ e.immutableResult = true

instance (e : TextConstruction) : Decidable (CreationOfImmutableTextUsingConcatenation e) := by
  unfold CreationOfImmutableTextUsingConcatenation
  infer_instance

end CWE
