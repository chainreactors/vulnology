import VulnologyTests.Assert
import VulnologyExamples.RaceContextSwitchExamples

namespace VulnologyTests.Rejections.RaceContextSwitchExamples

-- race-bound-switch-borrows-exposed-window
expect_proof_error
example : (
open CWE CWE.ContextSwitchRuntime in ContextSwitchRace (interpretation .bound) (initial .trusted)
) :=
by exact CWE.ContextSwitchExamples.trusted_to_untrusted_window

-- race-wrong-switch-fallback-overclaim
expect_proof_error
example : (
open CWE CWE.ContextSwitchRuntime in (perform .exposed [.beginSwitch 80 .untrusted, .request 81 .untrusted] (initial .trusted)).error = none
) :=
by rfl

-- race-late-error-erases-pending-behavior
expect_proof_error
example : (
open CWE CWE.ContextSwitchRuntime in (perform .exposed [.beginSwitch 80 .untrusted, .request 80 .untrusted, .unsupported 9] (initial .trusted)).state.proposals = []
) :=
by rfl

end VulnologyTests.Rejections.RaceContextSwitchExamples
