import Vulnology.CWE.AccessGranularityParent

namespace VulnologyTests.Proofs.AccessGranularityParent

theorem case_1220_grants_force_284 : (
open CWE in ∀ {R L C : Type} {m : AccessGranularity R L C} {d : AccessDistinction R} {s : AccessSetting L C} (intended effective : R → Prop), m.installed = some s → InsufficientAccessControlGranularity m d → (∀ r, d.grant r → m.permits s r) → (∀ r, d.restrict r → ¬ intended r) → ∃ control r, m.installed.map (fun setting => m.access setting intended effective) = some control ∧ d.restrict r ∧ ImproperAccessControl control r
) :=
@CWE.granularity_granting_required_access_implies_284

end VulnologyTests.Proofs.AccessGranularityParent
