import Vulnology.CWE.AdminOsInventory

namespace VulnologyTests.Proofs.AdminOsInventory

theorem case_1249_meaning : (
open CWE CWE.AdminInventory in ∀ {S E I : Type} {m : Model S E I} {s : S} , InconsistentAdministrativeOperatingSystemView m s ↔ SpecifiedBehavior.Violation m.contract s
) :=
Iff.rfl

theorem case_1249_mismatch : (
open CWE CWE.AdminInventory in ∀ {S E I : Type} {m : Model S E I} {s : S} {e id view}, m.administrative s → m.relevant s e → m.operatingSystem s e = some id → m.presented s e = some view → view ≠ some id → InconsistentAdministrativeOperatingSystemView m s
) :=
CWE.AdminInventory.mismatch

theorem case_1249_accurate : (
open CWE CWE.AdminInventory in ∀ {S E I : Type} {m : Model S E I} {s : S} , (∀ e id view, m.relevant s e → m.operatingSystem s e = some id → m.presented s e = some view → view = some id) → ¬ InconsistentAdministrativeOperatingSystemView m s
) :=
CWE.AdminInventory.accurate

theorem case_1249_unobserved : (
open CWE CWE.AdminInventory in ∀ {S E I : Type} {m : Model S E I} {s : S} , (∀ e, m.presented s e = none) → ¬ InconsistentAdministrativeOperatingSystemView m s
) :=
CWE.AdminInventory.no_presentation

theorem case_1249_omitted : (
open CWE CWE.AdminInventory in InconsistentAdministrativeOperatingSystemView (⟨true,true,some "map",some none⟩ : Assessment).model ()
) :=
(CWE.AdminInventory.Assessment.checked _).2 (by decide)

theorem case_1249_other_identity : (
open CWE CWE.AdminInventory in InconsistentAdministrativeOperatingSystemView (⟨true,true,some "map",some (some "other")⟩ : Assessment).model ()
) :=
(CWE.AdminInventory.Assessment.checked _).2 (by decide)

theorem case_1249_correct : (
open CWE CWE.AdminInventory in ¬ InconsistentAdministrativeOperatingSystemView (⟨true,true,some "map",some (some "map")⟩ : Assessment).model ()
) :=
(not_congr (CWE.AdminInventory.Assessment.checked _)).2 (by decide)

theorem case_1249_unseen : (
open CWE CWE.AdminInventory in ¬ InconsistentAdministrativeOperatingSystemView (⟨true,true,some "map",none⟩ : Assessment).model ()
) :=
(not_congr (CWE.AdminInventory.Assessment.checked _)).2 (by decide)

theorem case_1249_absent_os_resource : (
open CWE CWE.AdminInventory in ¬ InconsistentAdministrativeOperatingSystemView (⟨true,true,none,some (some "map")⟩ : Assessment).model ()
) :=
(not_congr (CWE.AdminInventory.Assessment.checked _)).2 (by decide)

theorem case_1249_independent_copies : (
open CWE CWE.AdminInventory in ∀ {S E I : Type} {m : Model S E I} {s : S} (c : Copies S E I), InconsistentAdministrativeOperatingSystemView m s → c.independent s → (∀ e, m.relevant s e → c.required s e) → (∀ e, c.primary s e = m.operatingSystem s e) → (∀ e shown, m.presented s e = some shown → c.replica s e = shown) → c.disagree s
) :=
CWE.AdminInventory.discrepancy_with_required_copies

theorem case_1249_direct_presentation : (
open CWE CWE.AdminInventory in ∀ {S E I : Type} {c : Copies S E I} {s}, ¬ c.independent s → ¬ c.disagree s
) :=
CWE.AdminInventory.single_projection_not_independent

theorem case_1249_to_1250 : (
open CWE CWE.AdminInventory in ∀ {S E I : Type} {m : Model S E I} {s : S} (c : Copies S E I), InconsistentAdministrativeOperatingSystemView m s → c.independent s → (∀ e, m.relevant s e → c.required s e) → (∀ e, c.primary s e = m.operatingSystem s e) → (∀ e shown, m.presented s e = some shown → c.replica s e = shown) → InconsistentSharedState (c.comparison s) ()
) :=
open CWE.AdminInventory in fun c wrong independent required system application => (c.disagree_iff _).mp (discrepancy_with_required_copies c wrong independent required system application)

theorem case_1249_misreported_direct_view_without_replicas : (
open CWE CWE.AdminInventory in let a : Assessment := ⟨true, true, some "item", some none⟩; let c : Copies Unit Unit String := ⟨fun _ => False, fun _ _ => True, fun _ _ => a.os, fun _ _ => none⟩; InconsistentAdministrativeOperatingSystemView a.model () ∧ ¬ InconsistentSharedState (c.comparison ()) ()
) :=
open CWE CWE.AdminInventory in by
  constructor
  · exact (Assessment.checked _).mpr rfl
  · intro bad
    exact ((Copies.disagree_iff ..).mpr bad).1

end VulnologyTests.Proofs.AdminOsInventory
