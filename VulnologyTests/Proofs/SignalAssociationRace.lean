import Vulnology.CWE.SignalAssociationRace

namespace VulnologyTests.Proofs.SignalAssociationRace

theorem case_831_joint_limited_entries : (
open CWE in ∀ {M E H S I C Q F R A K X : Type} (code : SignalHandlerCode H S Q F) (ex : SignalExecution M E H S I C) (timing : SignalTimingContract ex R A) (control : SignalReturnContract ex) (counts : SignalCardinalityContract ex K X) (initial : M) (handler : H) (scope : K), (code.inScope handler → ex.inScope handler) → (code.defined handler → ex.defined handler) → (∀ a b, a ≠ b → code.associated handler a → code.associated handler b → JointSignalEntries ex counts initial handler scope a b) → counts.requiresAtMostOnce handler scope .handlerEntry → MultipleSignalsSameHandler code handler → SignalHandlerRace ex timing control counts initial
) :=
@CWE.multiple_signals_with_joint_limited_entries_implies_race

end VulnologyTests.Proofs.SignalAssociationRace
