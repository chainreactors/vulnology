import Vulnology.CWE.CWE1220AccessGranularity
import Vulnology.CWE.AuthorizationRules

namespace CWE

/-- Bind specification to the installed layout and enabled controls. Intended
rights and effective access remain independent inputs. -/
def AccessGranularity.access (m : AccessGranularity R L C) (s : AccessSetting L C)
    (intended effective : R → Prop) : AccessControl R :=
  ⟨m.inScope, intended, m.permits s, effective⟩

theorem granularity_granting_required_access_implies_284 {m : AccessGranularity R L C}
    {d : AccessDistinction R} {s : AccessSetting L C} (intended effective : R → Prop)
    (installed : m.installed = some s) (child : InsufficientAccessControlGranularity m d)
    (available : ∀ r, d.grant r → m.permits s r) (forbidden : ∀ r, d.restrict r → ¬ intended r) :
    ∃ control r, m.installed.map (fun setting => m.access setting intended effective) = some control ∧
      d.restrict r ∧ ImproperAccessControl control r := by
  classical
  obtain ⟨_, _, ⟨_, _, _, inScope, _⟩, _, insufficient⟩ := child
  apply Classical.byContradiction
  intro none
  apply insufficient
  refine ⟨s, available, ?_⟩
  intro r restricted permitted
  exact none ⟨m.access s intended effective, r, by simp [installed], restricted,
    Or.inl ⟨inScope r (Or.inr restricted), forbidden r restricted, permitted⟩⟩

end CWE
