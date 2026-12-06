import VulnologyTests.Assert
import VulnologyExamples.SignalRaceExamples

namespace VulnologyTests.Rejections.SignalRaceExamples

-- signal-race-static-479-is-dynamic-race-overclaim
expect_proof_error
example : (
open CWE CWE.SignalRaceRuntime CWE.SignalRaceExamples in SignalHandlerRace (execution staticOnly) (timing staticOnly) (control staticOnly) (cardinality staticOnly) (initial staticOnly)
) :=
by exact CWE.SignalRaceExamples.nonreentrant_static_call_does_not_prove_dynamic_race.1

-- signal-race-static-828-is-dynamic-race-overclaim
expect_proof_error
example : (
open CWE CWE.SignalRaceRuntime CWE.SignalRaceExamples in SignalHandlerRace (execution staticInline) (timing staticInline) (control staticInline) (cardinality staticInline) (initial staticInline)
) :=
by exact CWE.SignalRaceExamples.async_unsafe_static_code_does_not_prove_dynamic_race.1

-- signal-race-safe-831-is-dynamic-race-overclaim
expect_proof_error
example : (
open CWE CWE.SignalRaceRuntime CWE.SignalRaceExamples in SignalHandlerRace (execution pureSignals) (timing pureSignals) (control pureSignals) (cardinality pureSignals) (initial pureSignals)
) :=
by exact CWE.SignalRaceExamples.safe_multiple_signal_association.1

-- signal-race-masked-request-is-actual-entry-overclaim
expect_proof_error
example : (
open CWE CWE.SignalRaceRuntime CWE.SignalRaceExamples in (step masked maskedBefore (.deliver 0)).entries.length = 1
) :=
by rfl

-- signal-race-guard-refusal-is-actual-observation-overclaim
expect_proof_error
example : (
open CWE CWE.SignalRaceRuntime CWE.SignalRaceExamples in guardedResult.observations = [⟨1, .primary, 1⟩]
) :=
by rfl

-- signal-race-refused-jump-is-transfer-overclaim
expect_proof_error
example : (
open CWE CWE.SignalRaceRuntime CWE.SignalRaceExamples in (step rejectedJump rejectedJumpBefore (.run 1)).transfers = [⟨1, .frame 99⟩]
) :=
by rfl

-- signal-race-entry-count-borrows-unexecuted-effect-overclaim
expect_proof_error
example : (
open CWE CWE.SignalRaceRuntime CWE.SignalRaceExamples in effectCount e4 90 .first .primary = 2
) :=
by rfl

-- signal-race-late-error-erases-actual-effect-overclaim
expect_proof_error
example : (
open CWE CWE.SignalRaceRuntime CWE.SignalRaceExamples in (perform entryOnce [.deliver 0, .run 1, .unsupported 9, .run 1] e0).state.primary = 0
) :=
by rfl

-- signal-race-independent-paths-are-one-history-overclaim
expect_proof_error
example : (
open CWE CWE.SignalRaceRuntime CWE.SignalRaceExamples in TransitionSystem.History.Valid (Step effectOnce) n0 incompatibleHistory n2
) :=
by exact TransitionSystem.History.record_valid (CWE.SignalRaceRuntime.step CWE.SignalRaceExamples.effectOnce) [] CWE.SignalRaceExamples.n0

end VulnologyTests.Rejections.SignalRaceExamples
