import Vulnology.CWE.ObjectFinalization
import Vulnology.Mod.SourceConventions

namespace CWE.ObjectFinalization

variable {O F : Type} [DecidableEq O] [DecidableEq F]

def convention (o : O) (index : Nat) : Conventions.Rule (ObjectFinalization O F) Nat Empty :=
  Conventions.reportedRule "finalize-after-use" .general fun h =>
    if UseOfObjectWithoutInvokingDestructor h o index then [index] else []

theorem approved (a : Conventions.Assessment (ObjectFinalization O F) Nat Empty) (o : O) (i : Nat)
    (selected : convention o i ∈ a.approved) (bad : UseOfObjectWithoutInvokingDestructor a.artifact o i) :
    InsufficientAdherenceToConventions a := by
  refine ⟨_,selected,rfl,(Conventions.reportedRule_violated_iff ..).mpr ?_⟩
  simp [bad]

omit [DecidableEq O] [DecidableEq F] in
theorem no_convention (h : ObjectFinalization O F) (o : O) (i : Nat)
    (bad : UseOfObjectWithoutInvokingDestructor h o i) :
    UseOfObjectWithoutInvokingDestructor h o i ∧ ¬ InsufficientAdherenceToConventions
      (⟨h,.sourceCode,[]⟩ : Conventions.Assessment _ Nat Empty) := by
  refine ⟨bad,?_⟩
  rintro ⟨_,empty,_⟩
  cases empty

end CWE.ObjectFinalization
