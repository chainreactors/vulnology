import Vulnology.CWE.SignalAssociationRace
import VulnologyExamples.SignalRaceExamples

namespace CWE.SignalAssociationExamples

open SignalRaceRuntime SignalRaceExamples

/-- Keep the two associations and the passive body of pureSignals. Only the
entry contract changes. Both dispatch steps have distinct invocation ids. -/
abbrev limited : Config := { pureSignals with firstEntry := .assertOnce }
private abbrev start := initial limited
private abbrev outer := step limited start (.deliver 0)
private abbrev inner := step limited outer (.deliver 1)

private theorem two_entries :
    JointSignalEntries (execution limited) (cardinality limited) start .first 90 .first .second := by
  let first : TransitionSystem.History.Move Machine Event := ⟨start, .deliver 0, outer⟩
  let second : TransitionSystem.History.Move Machine Event := ⟨outer, .deliver 1, inner⟩
  refine ⟨[first, second], inner, 1, 2, .frame 0, .frame 1, .cons rfl (.cons rfl (.nil _)), by decide, ?_, ?_⟩
  · exact .entry (earlier := []) (later := [second]) rfl (by decide) (by decide)
  · exact .entry (earlier := [first]) (later := []) rfl (by decide) (by decide)

theorem both_associations_reach_limited_entry :
    MultipleSignalsSameHandler (codeView limited) .first ∧
    SignalHandlerRace (execution limited) (timing limited) (control limited) (cardinality limited) start := by
  have associated : MultipleSignalsSameHandler (codeView limited) .first :=
    ⟨trivial, trivial, .first, .second, by decide, rfl, rfl⟩
  refine ⟨associated, multiple_signals_with_joint_limited_entries_implies_race _ _ _ _ _ _
    .first 90 (fun h => h) (fun h => h) ?_ (by decide) associated⟩
  intro a b ne _ _
  cases a <;> cases b
  · exact (ne rfl).elim
  · exact two_entries
  · exact two_entries.symm
  · exact (ne rfl).elim

/-- The existing timing witness uses two different signals of one handler.
Its incompatible access supplies the timing branch independently of entry limits. -/
theorem incompatible_nested_observation :
    MultipleSignalsSameHandler (codeView reentrant) .first ∧
    SignalHandlerRace (execution reentrant) (timing reentrant) (control reentrant) (cardinality reentrant)
      (initial reentrant) :=
  ⟨⟨trivial, trivial, .first, .second, by decide, rfl, rfl⟩, Or.inl same_handler_two_signals_reenter⟩

end CWE.SignalAssociationExamples
