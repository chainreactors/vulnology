import Vulnology.Theories.Material
import Vulnology.CWE.AppliedSettingSource
import Vulnology.CWE.ExternalInitialization

namespace CWE.InitializationTrust.Source
open AppliedSettingSource

structure Review where
  selection : Selection
  policyEnvironment : String
  internalState : Option Bool
  critical : Option Bool
  untrustedActors : Option (List String)
  writers : Option (List (String × Origin))
  deriving Lean.FromJson

structure Evidence where
  assignment : Assignment
  internalState : Bool
  critical : Bool
  untrustedActors : List String
  writers : List (String × Origin)

abbrev Evidence.policy (e : Evidence) : InitializationTrust Nat Origin String :=
  ⟨fun _ => e.internalState = true, fun _ => e.critical = true,
   fun a => a ∈ e.untrustedActors, fun a o => (a, o) ∈ e.writers⟩

def rule : Rule Review Evidence where
  selection := Review.selection
  policyEnvironment := Review.policyEnvironment
  interpret event r := do
    return ⟨event, ← CheckedInput.require (.missingFact "internalState") r.internalState,
      ← CheckedInput.require (.missingFact "critical") r.critical,
      ← CheckedInput.require (.missingFact "untrustedActors") r.untrustedActors,
      ← CheckedInput.require (.missingFact "writers") r.writers⟩
  meaning e := ExternalInitializationOfTrustedVariablesOrDataStores e.policy e.assignment
  check e := decide (e.assignment.operation = .initialize) && e.internalState && e.critical &&
    e.untrustedActors.any fun a => decide ((a, e.assignment.origin) ∈ e.writers)
  correct e := by
    simp [ExternalInitializationOfTrustedVariablesOrDataStores, Evidence.policy, List.any_eq_true, and_assoc]

end CWE.InitializationTrust.Source
