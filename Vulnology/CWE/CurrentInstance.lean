namespace CWE

variable {S O : Type}

/-- A destruction operation in instance code, with the calling and destroyed
objects interpreted in the same identity space. -/
structure DestructionCall (Site Object : Type) where
  site : Site
  current : Object
  destroyed : Object
  deriving DecidableEq

def ClassInstanceSelfDestruction (calls : List (DestructionCall S O)) : Prop :=
  ∃ call ∈ calls, call.current = call.destroyed

instance [DecidableEq S] [DecidableEq O] (calls : List (DestructionCall S O)) :
    Decidable (ClassInstanceSelfDestruction calls) := by unfold ClassInstanceSelfDestruction; infer_instance

end CWE
