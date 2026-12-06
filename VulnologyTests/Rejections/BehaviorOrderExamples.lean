import VulnologyTests.Assert
import VulnologyExamples.BehaviorOrderExamples

namespace VulnologyTests.Rejections.BehaviorOrderExamples

-- behavior-order-reversed-safe-overclaim
expect_proof_error
example : (
open CWE CWE.BehaviorOrderRuntime CWE.BehaviorOrderExamples in ¬IncorrectBehaviorOrder (model reversed)
) :=
open CWE CWE.BehaviorOrderRuntime CWE.BehaviorOrderExamples in approved_order_excludes_696 .actual

-- behavior-order-omission-order-overclaim
expect_proof_error
example : (
open CWE CWE.BehaviorOrderRuntime CWE.BehaviorOrderExamples in IncorrectBehaviorOrder (model empty)
) :=
open CWE CWE.BehaviorOrderRuntime CWE.BehaviorOrderExamples in reversed_is_696

end VulnologyTests.Rejections.BehaviorOrderExamples
