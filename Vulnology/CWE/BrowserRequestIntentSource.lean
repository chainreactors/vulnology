import Vulnology.CWE.BrowserRequestIntent
import Vulnology.Theories.BrowserOriginHeader
import Vulnology.Theories.CheckedInput

namespace CWE.BrowserRequest

inductive ReviewError where
  | unknownIntent | missingHistoricalRecord | unknownHistoricalAttribution
  deriving DecidableEq

def assessIntent (web possible : Bool) (checked : Option Bool) (intended : Option Bool) : Except ReviewError Bool :=
  (CheckedInput.require .unknownIntent intended).map fun will =>
    web && possible && (checked.isNone || (checked == some true && !will))

theorem assess_intent_iff (web possible will : Bool) (checked : Option Bool) :
    assessIntent web possible checked (some will) = .ok true ↔
      (intentObservation web will possible checked).failure () := by
  rw [intent_observation_iff]
  cases web <;> cases possible <;> cases will <;> rcases checked with _ | (_ | _) <;>
    simp [assessIntent, CheckedInput.require, Except.map]

def assessHistorical {Record : Type} (record : Option Record) (review : Record → Option Bool) : Except ReviewError Bool := do
  let attached ← CheckedInput.require .missingHistoricalRecord record
  CheckedInput.require .unknownHistoricalAttribution (review attached)

end CWE.BrowserRequest
