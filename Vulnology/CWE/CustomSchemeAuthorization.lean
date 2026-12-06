import Vulnology.CWE.AuthorizationRules

namespace CWE.CustomScheme

/-- A particular scheme-to-handler registration in a fixed deployment.
Effective access means the actor can reach that handler through this scheme. -/
structure Handler (Actor : Type) where
  custom : Prop
  registered : Prop
  callers : AccessControl Actor

end CWE.CustomScheme

namespace CWE

def ImproperAuthorizationInHandlerForCustomURLScheme (h : CustomScheme.Handler A) : Prop :=
  h.custom ∧ h.registered ∧ ∃ a, UnauthorizedAccess h.callers a

namespace CustomScheme

/-- The effective population is taken after platform delivery and application
checks. The published caller policy is independently supplied. -/
def population (custom installed : Bool) (actors delivered intended : List String) : Handler String :=
  ⟨custom = true,installed = true,⟨fun a => a ∈ actors,fun a => a ∈ intended,
    fun a => a ∈ delivered,fun a => a ∈ delivered⟩⟩

theorem population_iff (custom installed actors delivered intended) :
    ImproperAuthorizationInHandlerForCustomURLScheme (population custom installed actors delivered intended) ↔
      custom = true ∧ installed = true ∧ ∃ a ∈ actors, a ∉ intended ∧ a ∈ delivered := Iff.rfl

/-- A capability behind the entry point is a consequence only if the handler
makes it available to an admitted actor on this route. -/
theorem possible_effect {h : Handler A} {effect : A → Prop}
    (bad : ImproperAuthorizationInHandlerForCustomURLScheme h)
    (action : ∀ a, h.callers.effective a → effect a) :
    ∃ a, ¬ h.callers.intended a ∧ effect a := by
  obtain ⟨_,_,a,_,outside,allowed⟩ := bad
  exact ⟨a,outside,action a allowed⟩

end CustomScheme
end CWE
