import Vulnology.CWE.FileLinkRace
import Vulnology.CWE.CheckUseSource

namespace CWE.FileLinkChange.Examples

open CheckUseRuntime CheckUseExamples TransitionSystem.History

/-- In this finite interpretation a successful rebind installs a link identified
by its clock. The selected access immediately follows that installation. -/
def links : FileLinkChange Machine Event Designation Ticket ObjectId Nat where
  checkedObject state name _ original := state.resolve name = original
  replaces move name original clock := move.before.resolve name = original ∧
    move.before.clock = clock ∧ move.event = .rebind name (move.after.resolve name) ∧ move.after.failure = none
  accessedThrough move name clock target := move.before.resolve name = target ∧
    move.before.trace.getLast? = some (clock, .rebind name target, .advanced) ∧
    move.event = .use name ∧ move.after.failure = none
  intended _ _ target := target = .first

theorem installed_link_reached :
    RaceConditionEnablingLinkFollowing (interpretation .unchecked) links initial := by
  let checked := step .unchecked initial pathCheck
  let changed := step .unchecked checked replaceTarget
  let opened := step .unchecked changed (.use .primary)
  let install : Move Machine Event := ⟨checked, replaceTarget, changed⟩
  refine ⟨{ check := ⟨initial, pathCheck, checked⟩, install := install,
            access := ⟨changed, .use .primary, opened⟩, name := .primary, ticket := ownership,
            original := .first, target := .second, link := 1,
            reachable := ⟨[], .nil _⟩, checkStep := rfl, scope := trivial,
            status := ?_, held := ?_, checked := rfl, expected := rfl,
            between := ⟨[install], .cons rfl (.nil _), List.mem_cons_self⟩,
            replaced := ?_, accessStep := rfl, relies := ?_, followed := ?_, wrong := ?_ }⟩
  all_goals first | decide | exact ⟨rfl, rfl, rfl, rfl⟩ | exact fun h => nomatch h

theorem numeric_without_links (f : FileLinkChange Machine Event Designation Ticket ObjectId Empty) :
    TimeOfCheckUseRace (interpretation .unchecked) initial ∧
    ¬ RaceConditionEnablingLinkFollowing (interpretation .unchecked) f initial :=
  ⟨numeric_invalidation_is_toctou, fun ⟨w⟩ => w.link.elim⟩

end CWE.FileLinkChange.Examples
