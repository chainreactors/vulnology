import Vulnology.CWE.EmergentResource

namespace VulnologyTests.Proofs.EmergentResource

theorem case_1229_indirect : (
({} : CWE.EmergentResource.Sample).finding
) :=
by decide

theorem case_1229_ordinary_behavior : (
({ origin := none } : CWE.EmergentResource.Sample).finding
) :=
by decide

theorem case_1229_direct : (
¬ ({direct := some true} : CWE.EmergentResource.Sample).finding
) :=
by decide

theorem case_1229_preexisting : (
¬ ({prior := true} : CWE.EmergentResource.Sample).finding
) :=
by decide

theorem case_1229_same_resource : (
¬ ({origin := some true} : CWE.EmergentResource.Sample).finding
) :=
by decide

theorem case_1229_unrelated_change : (
¬ ({formed := false} : CWE.EmergentResource.Sample).finding
) :=
by decide

theorem case_1229_unrealized : (
¬ ({actual := false} : CWE.EmergentResource.Sample).finding
) :=
by decide

theorem case_1229_expected_design : (
¬ ({design := some true} : CWE.EmergentResource.Sample).finding
) :=
by decide

theorem case_1229_no_capability : (
¬ ({capable := false} : CWE.EmergentResource.Sample).finding
) :=
by decide

theorem case_1229_other_actor : (
¬ ({relevant := false} : CWE.EmergentResource.Sample).finding
) :=
by decide

theorem case_1229_allowed_use : (
¬ ({policy := some true} : CWE.EmergentResource.Sample).finding
) :=
by decide

theorem case_1229_unknown_policy : (
¬ ({policy := none} : CWE.EmergentResource.Sample).finding
) :=
by decide

theorem case_1229_to_664 : (
open CWE CWE.EmergentResource in ∀ {S E R G A U : Type} {m : Model S E R G A U} {initial b e a trace}, CreationOfEmergentResource m b e a → TransitionSystem.Runs m.lifecycle.step initial trace b → (∀ o r, Formation m b e a o r → m.lifecycle.inScope a r) → (∀ r g actor use, m.lifecycle.controlled a r → m.threatActor a actor → ¬ m.access.ExposedAt a g actor r use) → ImproperResourceControl m.lifecycle initial
) :=
@CWE.EmergentResource.to_664

theorem case_1229_without_obligation : (
open CWE CWE.EmergentResource in ({} : Sample).finding ∧ ¬ ImproperResourceControl ({} : Sample).model.lifecycle false
) :=
CWE.EmergentResource.without_lifecycle_obligation

end VulnologyTests.Proofs.EmergentResource
