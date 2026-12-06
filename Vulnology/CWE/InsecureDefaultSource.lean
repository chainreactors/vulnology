import Vulnology.Theories.Material
import Vulnology.CWE.AppliedSettingSource
import Vulnology.CWE.InsecureDefaultInitialization

namespace CWE.DefaultSettingPolicy.Source
open AppliedSettingSource

structure Review where
  selection : Selection
  policyEnvironment : String
  defaults : Option (List (Origin × String))
  intendedRoles : Option (List ReplacementRole)
  secureValues : Option (List String)
  deriving Lean.FromJson

structure Evidence where
  assignment : Assignment
  defaults : List (Origin × String)
  intendedRoles : List ReplacementRole
  secureValues : List String

abbrev Evidence.policy (e : Evidence) : DefaultSettingPolicy Nat Origin String :=
  ⟨fun _ origin value => (origin, value) ∈ e.defaults, fun _ _ _ role => role ∈ e.intendedRoles,
   fun _ value => value ∈ e.secureValues⟩

def rule : Rule Review Evidence where
  selection := Review.selection
  policyEnvironment := Review.policyEnvironment
  interpret event r := do
    return ⟨event, ← CheckedInput.require (.missingFact "defaults") r.defaults,
      ← CheckedInput.require (.missingFact "intendedRoles") r.intendedRoles,
      ← CheckedInput.require (.missingFact "secureValues") r.secureValues⟩
  meaning e := InitializationOfResourceWithInsecureDefault e.policy e.assignment
  check e := decide ((e.assignment.origin, e.assignment.value) ∈ e.defaults) &&
    (e.intendedRoles.any fun _ => true) && decide (e.assignment.value ∉ e.secureValues)
  correct e := by
    simp [InitializationOfResourceWithInsecureDefault, Evidence.policy, List.any_eq_true, and_assoc]

end CWE.DefaultSettingPolicy.Source
