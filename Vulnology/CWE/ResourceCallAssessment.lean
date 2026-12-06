import Vulnology.CWE.ReleaseCallTransfer
import Vulnology.CWE.ResourceTrace

namespace CWE.ResourceTrace

def Record.releaseAttempt (r : Nat) : Record → Bool
  | .free id _ _ _ | .closeHandle id _ _ | .deallocate id => id == r
  | _ => false

abbrev calls (records : List Record) : ReleaseCalls Nat (Fin records.length) where
  toStrict := (history records).toStrict
  opened r t := (recordAt records t).acquires r = true
  attempted r t := (recordAt records t).releaseAttempt r = true

inductive Rule where
  | missing | repeated | single | improper
  deriving DecidableEq

/-- Approved release sites, resolved to occurrences of the selected instance. -/
structure ReleaseCriterion where
  due : Bool
  permitted : List Nat

/-- Each rule consumes exactly the independent fact it needs at this occurrence. -/
def Rule.Policy : Rule → Type
  | .missing | .single => Bool
  | .repeated => Unit
  | .improper => ReleaseCriterion

structure Evidence (rule : Rule) where
  records : List Record
  moment : Fin records.length
  resource : Nat
  policy : rule.Policy

private abbrev Evidence.boundary (e : Evidence q) (due : Bool)
    (correct : Nat → Fin e.records.length → Prop) : ResourceRelease Nat (Fin e.records.length) where
  history := history e.records
  releaseDue r t := r = e.resource ∧ t = e.moment ∧ due = true
  correctRelease := correct

abbrev Evidence.release (e : Evidence .missing) :=
  e.boundary e.policy (fun r t => (recordAt e.records t).correctRelease r = true)

abbrev Evidence.approvedRelease (e : Evidence .improper) :=
  e.boundary e.policy.due (fun r t => r = e.resource ∧ t.val ∈ e.policy.permitted)

abbrev Evidence.singleContext (e : Evidence .single) :=
  (calls e.records).context e.moment (fun r => r = e.resource ∧ e.policy = true)

abbrev Rule.meaning : (q : Rule) → Evidence q → Prop
  | .missing, e => MissingResourceRelease e.release e.resource e.moment
  | .improper, e => ImproperResourceRelease e.approvedRelease e.resource e.moment
  | .repeated, e => MultipleReleasesOfSameResourceOrHandle (calls e.records) e.resource e.moment
  | .single, e => MultipleOperationsInSingleOperationContext e.singleContext e.resource () e.moment

instance (q : Rule) (e : Evidence q) : Decidable (q.meaning e) := by
  cases q <;> dsimp [Rule.Policy, Rule.meaning, Evidence.release, Evidence.approvedRelease, Evidence.boundary,
    ImproperResourceRelease, MissingResourceRelease, ResourceHistory.AtOrBefore,
    MultipleReleasesOfSameResourceOrHandle, ReleaseCalls.SinceOpen, calls, history,
    MultipleOperationsInSingleOperationContext, Evidence.singleContext, ReleaseCalls.context] <;> infer_instance

end CWE.ResourceTrace
