import Vulnology.Theories.Material
import Vulnology.CWE.WeightedState
import Vulnology.CWE.ReviewQueueTrace
import Vulnology.Theories.SourceInspectionRule

namespace CWE.QueueState
open StatePrediction FiniteRandomness

structure Review where
  first : ReviewQueue.Approval
  second : ReviewQueue.Approval
  population : Option String
  channel : Option String
  observedBound : Nat
  cutoff : Option (Nat × Nat)
  deriving Lean.FromJson

/-- The caller supplies both grounded receipt digests. SourceInspection passes
the first in its ordinary receipt revision parameter. -/
structure Reports where
  first : ReviewQueue.Report
  second : ReviewQueue.Report
  secondRevision : String

inductive Error where
  | firstReplay (why : ReviewQueue.Error) | secondReplay (why : ReviewQueue.Error)
  | duplicateConfiguration | differentRuntime | unknownPopulation | unknownChannel | invalidCutoff
  deriving DecidableEq

structure Evidence where
  population : Population Nat Nat
  observedBound : Nat
  cutoff : Concentration

def Evidence.meaning (e : Evidence) :=
  PredictableFromObservableState (.observed e.population) () oneGuess e.observedBound e.cutoff.lessThan

instance (e : Evidence) : Decidable e.meaning :=
  decidable_of_iff _ (e.population.verdict e.observedBound e.cutoff).symm

def inspect (r : Reports) (source sr firstRevision : String) (a : Review) : Except Error Evidence := do
  let first ← (ReviewQueue.observe r.first source sr firstRevision a.first).mapError Error.firstReplay
  let second ← (ReviewQueue.observe r.second source sr r.secondRevision a.second).mapError Error.secondReplay
  if r.first.toInvocation == r.second.toInvocation then throw .duplicateConfiguration
  if r.first.python_sha256 != r.second.python_sha256 then throw .differentRuntime
  if a.population != some "joint ticket weights for both disjoint configurations in one observer context" then
    throw .unknownPopulation
  let early ← match a.channel with
    | some "draw argument available before selection" => pure true
    | some "draw argument released after selection" | some "draw argument hidden" => pure false
    | _ => throw .unknownChannel
  let some (n,d) := a.cutoff | throw .invalidCutoff
  if d = 0 || d < n then throw .invalidCutoff
  let groups := [(r.first.bound, first.law), (r.second.bound, second.law)]
  return ⟨⟨groups, fun _ => early⟩, a.observedBound, ⟨n,d⟩⟩

def rule : SourceInspection.Rule Reports Review Error Evidence where
  inspect := inspect
  meaning := Evidence.meaning
  decideMeaning _ := inferInstance

end CWE.QueueState
