import VulnologyExamples.SignalAssociationExamples

namespace VulnologyTests.Proofs.SignalAssociationExamples

theorem case_831_two_deliveries_with_entry_limit : (
open CWE CWE.SignalRaceRuntime CWE.SignalAssociationExamples in MultipleSignalsSameHandler (codeView limited) .first ∧ SignalHandlerRace (execution limited) (timing limited) (control limited) (cardinality limited) (initial limited)
) :=
CWE.SignalAssociationExamples.both_associations_reach_limited_entry

theorem case_831_two_signals_with_incompatible_observation : (
open CWE CWE.SignalRaceRuntime CWE.SignalRaceExamples in MultipleSignalsSameHandler (codeView reentrant) .first ∧ SignalHandlerRace (execution reentrant) (timing reentrant) (control reentrant) (cardinality reentrant) (initial reentrant)
) :=
CWE.SignalAssociationExamples.incompatible_nested_observation

end VulnologyTests.Proofs.SignalAssociationExamples
