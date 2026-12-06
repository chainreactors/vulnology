namespace CWE.Struts

/-- Complete input-processing scope for the deployed application. Each entry lists
the frameworks actually used to validate input there, including alternative providers. -/
structure FrameworkUse (Site Framework : Type) where
  inputSites : List Site
  validations : Site → List Framework

end CWE.Struts

namespace CWE

def StrutsValidationFrameworkNotUsed {S F : Type} (app : Struts.FrameworkUse S F) : Prop :=
  app.inputSites ≠ [] ∧ ∀ site ∈ app.inputSites, app.validations site = []

theorem Struts.framework_call {S F : Type} {app : FrameworkUse S F} {site framework}
    (reachable : site ∈ app.inputSites) (used : framework ∈ app.validations site) :
    ¬ StrutsValidationFrameworkNotUsed app := by
  intro absent
  rw [absent.2 site reachable] at used
  exact List.not_mem_nil used

end CWE
