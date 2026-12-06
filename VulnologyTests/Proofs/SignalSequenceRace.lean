import Vulnology.CWE.SignalSequenceRace

namespace VulnologyTests.Proofs.SignalSequenceRace

theorem case_828_repetition_only_implies_race : (
open CWE CWE.SignalRaceRuntime in ∀ {config : Config} {handler : Handler}, (∀ op ∈ config.code handler, ¬ (codeView config).AsyncUnsafe op) → SignalHandlerAsyncUnsafe (codeView config) handler → SignalHandlerRace (execution config) (timing config) (control config) (cardinality config) (initial config)
) :=
@CWE.SignalRaceRuntime.repetition_only_async_unsafe_implies_race

end VulnologyTests.Proofs.SignalSequenceRace
