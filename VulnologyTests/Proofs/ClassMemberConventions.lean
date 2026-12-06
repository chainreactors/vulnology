import Vulnology.CWE.ClassMemberConventions

namespace VulnologyTests.Proofs.ClassMemberConventions

theorem case_1082_approved_convention : (
open CWE ClassMemberConventions in ∀ {S O : Type} [DecidableEq O] (a : Conventions.Assessment (List (DestructionCall S O)) (DestructionCall S O) Empty), selfRule S O ∈ a.approved → ClassInstanceSelfDestruction a.artifact → InsufficientAdherenceToConventions a
) :=
@CWE.ClassMemberConventions.selfApproved

theorem case_1098_approved_convention : (
open CWE ClassMemberConventions in ∀ {F M : Type} (a : Conventions.Assessment (List (DataMember F M)) (DataMember F M) Empty), pointerRule F M ∈ a.approved → PointerWithoutCopyOrConstructor a.artifact → InsufficientAdherenceToConventions a
) :=
@CWE.ClassMemberConventions.pointerApproved

theorem case_1082_without_convention : (
open CWE ClassMemberConventions in ∃ a : List (DestructionCall Nat Nat), ClassInstanceSelfDestruction a ∧ ¬ InsufficientAdherenceToConventions (⟨a, .sourceCode, []⟩ : Conventions.Assessment _ (DestructionCall Nat Nat) Empty)
) :=
by exact ⟨[⟨7, 3, 3⟩], by decide, CWE.ClassMemberConventions.withoutApproval _⟩

theorem case_1098_without_convention : (
open CWE ClassMemberConventions in ∃ a : List (DataMember Nat Nat), PointerWithoutCopyOrConstructor a ∧ ¬ InsufficientAdherenceToConventions (⟨a, .sourceCode, []⟩ : Conventions.Assessment _ (DataMember Nat Nat) Empty)
) :=
by exact ⟨[⟨3, true, []⟩], by decide, CWE.ClassMemberConventions.withoutApproval _⟩

end VulnologyTests.Proofs.ClassMemberConventions
