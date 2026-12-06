import VulnologyTests.Assert
import Vulnology.CWE.Initialization

namespace VulnologyTests.Rejections.Initialization

-- initialization-raw-physical-word-is-initialized-overclaim
expect_proof_error
example : (
CWE.InitializationProtocol.initializationState CWE.InitializationExamples.environment CWE.InitializationExamples.raw.state CWE.InitializationExamples.cell = .ok .initialized
) :=
by rfl

-- initialization-automatic-zero-is-initialized-overclaim
expect_proof_error
example : (
CWE.InitializationProtocol.initializationState CWE.InitializationExamples.environment CWE.InitializationExamples.automatic.state CWE.InitializationExamples.cell = .ok .initialized
) :=
by rfl

-- initialization-correct-zero-is-missing-overclaim
expect_proof_error
example : (
CWE.MissingVariableInitialization CWE.InitializationExamples.correct.model CWE.InitializationExamples.whole 3
) :=
CWE.InitializationExamples.missing_critical_variable_needs_no_use

-- initialization-wrong-value-is-missing-overclaim
expect_proof_error
example : (
CWE.MissingResourceInitialization CWE.InitializationExamples.wrong.model CWE.InitializationExamples.whole 3
) :=
CWE.InitializationExamples.missing_critical_resource_needs_no_use

-- initialization-one-field-initializes-all-overclaim
expect_proof_error
example : (
CWE.InitializationProtocol.initializationState CWE.InitializationExamples.environment CWE.InitializationExamples.partiallyInitialized.state CWE.InitializationExamples.whole = .ok .initialized
) :=
by rfl

-- initialization-future-deadline-is-already-missing-overclaim
expect_proof_error
example : (
CWE.MissingResourceInitialization CWE.InitializationExamples.early.model CWE.InitializationExamples.whole 1
) :=
CWE.InitializationExamples.missing_critical_resource_needs_no_use

-- initialization-noncritical-is-missing-critical-overclaim
expect_proof_error
example : (
CWE.MissingResourceInitialization CWE.InitializationExamples.noncritical.model CWE.InitializationExamples.whole 1
) :=
CWE.InitializationExamples.missing_critical_resource_needs_no_use

-- initialization-missing-value-becomes-zero-overclaim
expect_proof_error
example : (
(CWE.InitializationProtocol.store CWE.InitializationExamples.environment CWE.InitializationExamples.raw.state ⟨CWE.InitializationExamples.pointer, .scalar, none⟩).2 = .stored ⟨1, 1, 0, some 77, 0, .explicit⟩
) :=
by rfl

-- initialization-unknown-target-is-uninitialized-overclaim
expect_proof_error
example : (
CWE.InitializationProtocol.knowledge CWE.InitializationExamples.environment CWE.InitializationProtocol.initial CWE.InitializationExamples.cell = some .uninitialized
) :=
by rfl

-- initialization-old-assignment-initializes-new-lifetime-overclaim
expect_proof_error
example : (
CWE.InitializationProtocol.initializationState CWE.InitializationExamples.environment CWE.InitializationExamples.replacement.state ⟨2, some 0⟩ = .ok .initialized
) :=
by rfl

-- initialization-undefined-preserves-usable-heap-overclaim
expect_proof_error
example : (
CWE.InitializationExamples.afterUndefined.state.heap = CWE.InitializationExamples.undefinedRaw.state.heap
) :=
by rfl

-- initialization-checked-caller-uses-uninitialized-overclaim
expect_proof_error
example : (
(CWE.InitializationProtocol.run CWE.InitializationProtocol.checked CWE.InitializationExamples.environment CWE.InitializationProtocol.initial CWE.InitializationExamples.missingCaller).2 = .used { CWE.InitializationExamples.rawUse with occurrence := 2 }
) :=
by rfl

-- initialization-missing-means-actual-use-overclaim
expect_proof_error
example : (
CWE.InitializationExamples.raw.state.uses = [CWE.InitializationExamples.rawUse]
) :=
by rfl

-- initialization-wrong-value-satisfies-full-contract-overclaim
expect_proof_error
example : (
CWE.InitializationProtocol.approved CWE.InitializationExamples.environment CWE.InitializationExamples.wrong.state CWE.InitializationExamples.whole = .ok true
) :=
by rfl

end VulnologyTests.Rejections.Initialization
