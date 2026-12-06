import Vulnology.CWE.PrivateVariableExposure

namespace CWE.Encapsulation.ProvisionExamples

def read : SelectedAccess := ⟨1, 2, .publicAccess, .privateAccess, [7], true⟩

/-- The observation records the site and whether this value actually reached
the caller. Authorization is a separate input, including unknown. -/
def observed (policy : Option Bool) : MethodProvision (Nat × Bool) Nat Unit Unit Nat Nat where
  invoked := fun _ => 1
  provided := fun o _ _ v site => v = 2 ∧ site = o.1 ∧ o.2 = true
  intended := fun _ _ _ _ _ => policy

theorem read_critical : AccessToCriticalPrivateVariableViaPublicMethod read.model read.Critical 1 2 :=
  (SelectedAccess.violated_iff read).mp rfl

theorem observed_denied : ExposureOfResourceToWrongSphere (read.model.exposure (observed (some false))) (7, true) := by
  refine ⟨(), (), 2, 7, ?_⟩
  exact (MethodAccess.critical_exposure_iff _ _ read.Critical _ _ _ _ _ ⟨rfl, rfl⟩).mpr
    ⟨read_critical, ⟨rfl, rfl, by decide⟩, ⟨rfl, rfl, rfl⟩, rfl⟩

theorem internal_only (policy) : ¬ ExposureOfResourceToWrongSphere (read.model.exposure (observed policy)) (7, false) :=
  MethodAccess.no_provision_excludes_exposure _ _ _ (fun _ _ _ _ h => Bool.noConfusion h.2.2)

theorem different_site : ¬ ExposureOfResourceToWrongSphere (read.model.exposure (observed (some false))) (9, true) := by
  rintro ⟨_, _, _, site, ⟨_, _, ⟨_, _, accessed⟩, ⟨_, reached, _⟩⟩, _⟩
  change site ∈ [7] at accessed
  change site = 9 at reached
  simp [reached] at accessed

theorem unknown_policy (o) : ¬ ExposureOfResourceToWrongSphere (read.model.exposure (observed none)) o :=
  unknown_intent_excludes_confirmed_668 (fun _ _ _ _ => rfl)

end CWE.Encapsulation.ProvisionExamples
