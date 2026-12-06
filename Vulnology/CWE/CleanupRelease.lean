import Vulnology.Mod.IncompleteCleanupRuntime
import Vulnology.CWE.ResourceReleaseRules

namespace CWE

theorem incompleteCleanup_implies_improperRelease
    {cleanup : SupportingResourceCleanup Resource Moment} {release : ResourceRelease Resource Moment}
    {resource boundary} (incomplete : IncompleteCleanup cleanup resource boundary)
    (scope : cleanup.inScope resource boundary → release.history.inScope resource boundary)
    (due : cleanup.cleanupDue resource boundary → release.releaseDue resource boundary)
    (completesCleanup : ∀ tick, release.history.AtOrBefore tick boundary →
      release.history.released resource tick → release.correctRelease resource tick →
      cleanup.completedAsRequired resource boundary = some true) :
    ImproperResourceRelease release resource boundary := by
  obtain ⟨covered, _, _, deadline, _, unfinished⟩ := incomplete
  refine ⟨scope covered, due deadline, ?_⟩
  rintro ⟨tick, onTime, released, correct⟩
  simp [completesCleanup tick onTime released correct] at unfinished

namespace IncompleteCleanupRuntime

def releaseContract (run : ActualRun) : ResourceRelease Pointer Nat :=
  let events := run.result.state.trace
  let ended := fun (pointer : Pointer) (tick : Nat) (boundary : Boundary) =>
    events[tick]? = some (.ended boundary) ∧ boundary.birth.pointer = pointer
  let acquired := fun (pointer : Pointer) (tick : Nat) (birth : Birth) =>
    events[tick]? = some (.acquired birth) ∧ birth.pointer = pointer
  let released := fun (pointer : Pointer) (tick : Nat) => events[tick]? = some (.completed pointer .release)
  { history := {
      before := Nat.lt
      irreflexive := Nat.lt_irrefl
      transitive := Nat.lt_trans
      inScope := fun pointer tick => ∃ boundary, ended pointer tick boundary
      acquired := fun pointer tick => ∃ birth, acquired pointer tick birth
      lifetimeEnded := released
      released := released
      expired := fun _ _ => False
      revoked := fun _ _ => False
      operates := fun pointer tick => ∃ index epoch, events[tick]? = some (.used pointer index epoch) }
    releaseDue := fun pointer tick => ∃ boundary, ended pointer tick boundary ∧
      (boundary.birth.declaration.obligation = some .release ∨
        boundary.birth.declaration.obligation = some .eraseAndRelease)
    correctRelease := fun pointer tick => ∃ birth, birth.created < tick ∧ acquired pointer birth.created birth }

end IncompleteCleanupRuntime
end CWE
