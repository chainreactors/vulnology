import Vulnology.Theories.Material
import Vulnology.CWE.VariableDefault
import Vulnology.CWE.AppliedSettingSource

namespace CWE.VariableDefaults.Source

open AppliedSettingSource

/-- Each admitted table is reviewed for this declaration and installation.
The pairs enumerate the full "at least as secure" relation in that context.
The alternatives table lists values the implementation can actually use. -/
structure Review where
  selection : Selection
  policyEnvironment : String
  defaults : Option (List (Origin × String))
  secureValues : Option (List String)
  alternatives : Option (List String)
  comparisons : Option (List (String × String))
  deriving Lean.FromJson

structure Evidence where
  assignment : Assignment
  defaults : List (Origin × String)
  secureValues : List String
  alternatives : List String
  comparisons : List (String × String)

def Evidence.policy (e : Evidence) : VariableDefaults Nat Origin String where
  internal r := r = e.assignment.resource
  designated r o v := r = e.assignment.resource ∧ (o, v) ∈ e.defaults
  secure _ v := v ∈ e.secureValues
  possible _ v := v ∈ e.alternatives
  atLeastAsSecure _ a b := (a, b) ∈ e.comparisons

def rule : Rule Review Evidence where
  selection := Review.selection
  policyEnvironment := Review.policyEnvironment
  interpret event review := do
    return ⟨event, ← CheckedInput.require (.missingFact "defaults") review.defaults,
      ← CheckedInput.require (.missingFact "secureValues") review.secureValues,
      ← CheckedInput.require (.missingFact "alternatives") review.alternatives,
      ← CheckedInput.require (.missingFact "comparisons") review.comparisons⟩
  meaning e := InsecureDefaultVariableInitialization e.policy e.assignment
  check e :=
    let v := e.assignment.value
    decide (e.assignment.operation = .initialize) && e.defaults.contains (e.assignment.origin, v) &&
      (!e.secureValues.contains v || e.alternatives.any fun w =>
        e.comparisons.contains (w, v) && !(e.comparisons.contains (v, w)))
  correct e := by
    simp [InsecureDefaultVariableInitialization, Evidence.policy, strongerAvailable,
      List.any_eq_true, and_assoc]

end CWE.VariableDefaults.Source
