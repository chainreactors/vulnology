namespace CWE

/-- Complete syntax projection for one invokable. Nested invokables have
separate inventories even when their declarations lie in a finalizer. -/
structure FinallyScope (Block : Type u) (Statement : Type v) where
  finalizers : List Block
  returns : List Statement
  contains : Block → Statement → Prop

def ReturnInsideFinally (s : FinallyScope Block Statement) : Prop :=
  ∃ block ∈ s.finalizers, ∃ statement ∈ s.returns, s.contains block statement

instance (s : FinallyScope Block Statement) [DecidableRel s.contains] : Decidable (ReturnInsideFinally s) := by
  unfold ReturnInsideFinally
  infer_instance

theorem noReturnInsideFinally_iff (s : FinallyScope Block Statement) :
    ¬ ReturnInsideFinally s ↔ ∀ block ∈ s.finalizers, ∀ statement ∈ s.returns, ¬ s.contains block statement := by
  simp [ReturnInsideFinally]

end CWE
