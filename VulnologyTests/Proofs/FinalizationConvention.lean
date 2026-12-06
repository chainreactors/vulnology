import Vulnology.CWE.FinalizationConvention

namespace VulnologyTests.Proofs.FinalizationConvention

theorem case_1091_to_1076 : (
open CWE in ∀ {O F : Type} [DecidableEq O] [DecidableEq F] (a : Conventions.Assessment (ObjectFinalization O F) Nat Empty) (o : O) (i : Nat), ObjectFinalization.convention o i ∈ a.approved → UseOfObjectWithoutInvokingDestructor a.artifact o i → InsufficientAdherenceToConventions a
) :=
@CWE.ObjectFinalization.approved

theorem case_1091_no_finalization_convention : (
open CWE in ∀ {O F : Type} (h : ObjectFinalization O F) (o : O) (i : Nat), UseOfObjectWithoutInvokingDestructor h o i → UseOfObjectWithoutInvokingDestructor h o i ∧ ¬ InsufficientAdherenceToConventions (⟨h,.sourceCode,[]⟩ : Conventions.Assessment _ Nat Empty)
) :=
@CWE.ObjectFinalization.no_convention

end VulnologyTests.Proofs.FinalizationConvention
