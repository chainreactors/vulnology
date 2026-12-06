import VulnologyTests.Assert
import VulnologyExamples.LowLevelFunctionalityExamples

namespace VulnologyTests.Rejections.LowLevelFunctionalityExamples

-- 695-reject-declaration-as-violation
expect_proof_error
example : (
open CWE CWE.LowLevelFunctionalityExamples in UseOfLowLevelFunctionality { model with uses := [] } lowLevel
) :=
by exact CWE.LowLevelFunctionalityExamples.explicit_required_low_level_use

-- 695-reject-high-level-as-violation
expect_proof_error
example : (
open CWE CWE.LowLevelFunctionalityExamples in UseOfLowLevelFunctionality model (fun _ => False)
) :=
by exact CWE.LowLevelFunctionalityExamples.explicit_required_low_level_use

-- 695-reject-permitted-as-violation
expect_proof_error
example : (
open CWE CWE.LowLevelFunctionalityExamples in UseOfLowLevelFunctionality { model with policy := ⟨7, [(1, .permitted)]⟩ } lowLevel
) :=
by exact CWE.LowLevelFunctionalityExamples.explicit_required_low_level_use

-- 695-reject-optional-as-violation
expect_proof_error
example : (
open CWE CWE.LowLevelFunctionalityExamples in UseOfLowLevelFunctionality { model with required := fun _ => False } lowLevel
) :=
by exact CWE.LowLevelFunctionalityExamples.explicit_required_low_level_use

end VulnologyTests.Rejections.LowLevelFunctionalityExamples
