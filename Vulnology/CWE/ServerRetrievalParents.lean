import Vulnology.CWE.ServerRetrieval
import Vulnology.CWE.ExternalReference
import Vulnology.CWE.IntermediaryOrigin

namespace CWE.ServerRetrieval

def Model.controlledReference (m : Model O S N D C) (controls : O → N → Prop) : ControlledReference O N D :=
  ⟨⟨m.server, fun o n => ∃ s, m.received o s n, m.resolved, m.expected,
     fun o n d => ∃ contents, m.retrieved o n d contents⟩, controls⟩

def Model.intermediary (m : Model O S N D C) (outside : O → D → Prop) (preserves : O → S → N → D → Prop) :
    Intermediary O S N D := ⟨m.received, m.fetched, outside, preserves⟩

theorem to_610 {m : Model O S N D C} {o} (controls : O → N → Prop)
    (bad : ServerSideRequestForgery m o)
    (crossed : ∀ s n d, m.received o s n → m.fetched o n d → ¬ m.ensures o s d →
      controls o n ∧ ¬ m.expected o d) :
    ExternallyControlledReferenceToAnotherSphere (m.controlledReference controls) o := by
  obtain ⟨server, s, n, d, input, fetch, lack⟩ := bad
  obtain ⟨control, outside⟩ := crossed s n d input fetch lack
  exact ⟨n, d, server, ⟨s, input⟩, control, fetch.1, fetch.2, outside⟩

theorem to_441 {m : Model O S N D C} {o} (outside : O → D → Prop) (preserves : O → S → N → D → Prop)
    (bad : ServerSideRequestForgery m o)
    (forwarded : ∀ s n d, m.received o s n → m.fetched o n d → ¬ m.ensures o s d →
      outside o d ∧ ¬ preserves o s n d) :
    UnintendedProxyOrIntermediary (m.intermediary outside preserves) o := by
  obtain ⟨_, s, n, d, input, fetch, lack⟩ := bad
  obtain ⟨external, lost⟩ := forwarded s n d input fetch lack
  exact ⟨s, n, d, input, fetch, external, lost⟩

/-- A math-only record: the observed destination is expected, but the same
upstream is admitted to another destination outside the independent policy. -/
def broadAdmission : Model Unit Unit Unit Bool Unit :=
  ⟨fun _ => True, fun _ _ _ => True, fun _ _ d => d = true, fun _ _ d _ => d = true,
   fun _ _ _ => True, fun _ d => d = true⟩

theorem expected_fetch_unensured : ServerSideRequestForgery broadAdmission () := by
  refine ⟨trivial, (), (), true, trivial, ⟨rfl, (), rfl⟩, ?_⟩
  exact fun sufficient => Bool.noConfusion (sufficient.2 false trivial)

theorem no_actual_sphere_crossing :
    ¬ ExternallyControlledReferenceToAnotherSphere (broadAdmission.controlledReference (fun _ _ => True)) () :=
  ControlledReference.contained _ () (fun _ _ ⟨_, actual⟩ => actual)

theorem preserved_origin :
    ¬ UnintendedProxyOrIntermediary (broadAdmission.intermediary (fun _ _ => True) (fun _ _ _ _ => True)) () := by
  rintro ⟨_, _, _, _, _, _, lost⟩
  exact lost trivial

end CWE.ServerRetrieval
