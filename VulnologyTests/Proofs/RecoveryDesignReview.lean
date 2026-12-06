import Vulnology.CWE.RecoveryDesignReview

namespace VulnologyTests.Proofs.RecoveryDesignReview

theorem case_636_established_recovery_principle : (
open CWE in ∀ {R S A : Type} [DecidableEq R] {sites : List S} {review : A → S → RecoveryMenu R} {assessment : Conventions.Assessment A S Empty} {established : Conventions.Rule A S Empty → Prop} {s}, s ∈ sites → RecoveryMenu.principle sites review ∈ assessment.approved → established (RecoveryMenu.principle sites review) → NotFailingSecurely (review assessment.artifact s).model () → ViolationOfSecureDesignPrinciples assessment established
) :=
@CWE.RecoveryMenu.established_recovery_violation

end VulnologyTests.Proofs.RecoveryDesignReview
