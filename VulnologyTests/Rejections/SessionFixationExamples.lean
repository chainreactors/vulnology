import VulnologyTests.Assert
import VulnologyExamples.SessionFixationExamples

namespace VulnologyTests.Rejections.SessionFixationExamples

-- session-fixation-reuse-safety-overclaim
expect_proof_error
example : (
¬ CWE.SessionFixation CWE.SessionFixationExamples.vulnerableModel .origin .association .creation .use
) :=
CWE.SessionFixationExamples.repaired_excludes_fixation

-- session-fixation-client-cookie-safety-overclaim
expect_proof_error
example : (
¬ CWE.SessionFixation CWE.SessionFixationExamples.clientChangedModel .origin .association .creation .use
) :=
CWE.SessionFixationExamples.repaired_excludes_fixation

-- session-fixation-rotation-alias-survives-overclaim
expect_proof_error
example : (
CWE.SessionIdentifierProtocol.resolve CWE.SessionFixationExamples.repaired.aliases CWE.SessionFixationExamples.old = some 21
) :=
by rfl

-- session-fixation-guessing-new-is-old-fixation-overclaim
expect_proof_error
example : (
CWE.SessionFixation (CWE.SessionFixationExamples.model CWE.SessionFixationExamples.environment CWE.SessionIdentifierProtocol.initial { CWE.SessionFixationExamples.capabilities with presentation := [(9, CWE.SessionFixationExamples.fresh)] } { CWE.SessionFixationExamples.scenario with use := { CWE.SessionFixationExamples.use with identifier := some CWE.SessionFixationExamples.fresh } } CWE.SessionExamples.original CWE.SessionIdentifierProtocol.complete) .origin .association .creation .use
) :=
CWE.SessionFixationExamples.reused_identifier_fixates

-- session-fixation-reject-valid-session-overclaim
expect_proof_error
example : (
(CWE.SessionIdentifierProtocol.serve CWE.SessionFixationExamples.environment CWE.SessionFixationExamples.repaired { CWE.SessionFixationExamples.use with identifier := some CWE.SessionFixationExamples.fresh, actor := 7 }).core.protectedValue = 0
) :=
by rfl

end VulnologyTests.Rejections.SessionFixationExamples
