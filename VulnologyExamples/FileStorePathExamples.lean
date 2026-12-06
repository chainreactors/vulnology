import Vulnology.CWE.FileStorePathProperties

/-! Local counterexamples make the checked-root premises explicit. These
examples use the original walker and resolver, including their first errors. -/
namespace CWE.FileInformationRuntime.PathBoundaries

private def cyclicRoot : Node := ⟨0, some 0, 1, .directory⟩
private def canonicalRoutes : List (Path × Route) := [([], .direct), ([1], .direct), ([1, 1], .direct)]

theorem root_parent_check_cannot_be_omitted :
    nodeById [cyclicRoot] 0 = .ok cyclicRoot ∧
    walk [cyclicRoot] cyclicRoot [] = .ok cyclicRoot ∧
    walk [cyclicRoot] cyclicRoot [1] = .ok cyclicRoot ∧
    ([] : Path) ≠ [1] ∧
    resolveWithRoutes canonicalRoutes [cyclicRoot] [] = .error .ambiguousPath := by
  exact ⟨rfl, rfl, rfl, by decide, rfl⟩

private def uncheckedStart : Node := ⟨0, none, 0, .directory⟩

theorem original_root_lookup_cannot_be_replaced_by_an_unchecked_start :
    uncheckedStart.parent = none ∧
    nodeById [cyclicRoot] 0 ≠ .ok uncheckedStart ∧
    walk [cyclicRoot] uncheckedStart [1] = .ok cyclicRoot ∧
    walk [cyclicRoot] uncheckedStart [1, 1] = .ok cyclicRoot ∧
    ([1] : Path) ≠ [1, 1] := by
  refine ⟨rfl, ?_, rfl, rfl, by decide⟩
  intro impossible
  have wrongParent : (some 0 : Option Nat) = none :=
    congrArg Node.parent (Except.ok.inj impossible)
  cases wrongParent

end CWE.FileInformationRuntime.PathBoundaries
