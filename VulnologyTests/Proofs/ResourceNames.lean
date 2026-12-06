import Vulnology.Mod.ResourceNames

namespace VulnologyTests.Proofs.ResourceNames

theorem case_641_actual_identifier_to_99 : (
open CWE CWE.ResourceNaming.Examples in ImproperRestrictionOfResourceNames (names true true none none) () ∧ ImproperControlOfResourceIdentifiers (names true true none none) ()
) :=
CWE.ResourceNaming.Examples.possible_outside

theorem case_641_returned_name_without_identifier : (
open CWE CWE.ResourceNaming.Examples in ImproperRestrictionOfResourceNames (names false true none none) () ∧ ¬ ImproperControlOfResourceIdentifiers (names false true none none) ()
) :=
CWE.ResourceNaming.Examples.built_only

theorem case_99_contained_resolutions : (
open CWE CWE.ResourceNaming.Examples in ¬ ImproperControlOfResourceIdentifiers (names true false none none) ()
) :=
CWE.ResourceNaming.Examples.contained

theorem case_99_outside_possible_observed_inside : (
open CWE CWE.ResourceNaming.Examples in ImproperControlOfResourceIdentifiers (names true true none none) () ∧ ∀ n r, (names true true none none).reference.uses () n r → (names true true none none).reference.intended () r
) :=
CWE.ResourceNaming.Examples.all_observed_targets_inside

theorem case_641_performed_incorrect_acceptance : (
open CWE CWE.ResourceNaming.Examples in ImproperRestrictionOfResourceNames (names false false (some true) none) ()
) :=
CWE.ResourceNaming.Examples.wrong_admission

theorem case_641_effective_correct_denial : (
open CWE CWE.ResourceNaming.Examples in ¬ ImproperRestrictionOfResourceNames (names false false (some false) none) ()
) :=
CWE.ResourceNaming.Examples.correct_denial

theorem case_641_ignored_correct_denial : (
open CWE CWE.ResourceNaming.Examples in ImproperRestrictionOfResourceNames (names true true (some false) (some false)) () ∧ ImproperControlOfResourceIdentifiers (names true true (some false) (some false)) ()
) :=
CWE.ResourceNaming.Examples.ignored_denial

end VulnologyTests.Proofs.ResourceNames
