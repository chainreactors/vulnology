import Vulnology.CWE.RecoveryMenu
import Vulnology.CWE.SecureDesignPrinciples

namespace CWE.RecoveryMenu

/-- The independent assessment selects the established principle. Its inspection
reports exactly the sites where the reviewed failure design forces weaker recovery. -/
def principle [DecidableEq R] (sites : List S) (review : A → S → RecoveryMenu R) :=
  Conventions.reportedRule "secure recovery" .general fun artifact =>
    sites.filter fun s => (review artifact s).violated

theorem established_recovery_violation [DecidableEq R] {sites : List S} {review : A → S → RecoveryMenu R}
    {assessment : Conventions.Assessment A S Empty} {established} {s}
    (covered : s ∈ sites) (approved : principle sites review ∈ assessment.approved)
    (recognized : established (principle sites review))
    (bad : NotFailingSecurely (review assessment.artifact s).model ()) :
    ViolationOfSecureDesignPrinciples assessment established := by
  refine ⟨_, approved, recognized, (Conventions.reportedRule_violated_iff _ _ _ _).mpr ?_⟩
  apply List.ne_nil_of_mem (a := s)
  exact List.mem_filter.mpr ⟨covered, (correct _).mpr bad⟩

end CWE.RecoveryMenu
