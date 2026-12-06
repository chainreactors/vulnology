/- Standalone usage: import CWE.Material. The engine preimports it.
   Domain types and provenance conditions are ordinary user-defined Lean. -/
open Lean

structure Exchange where
  actor : String
  owner : String
  status : Nat
  body : String
  deriving FromJson, DecidableEq

structure Ledger where
  authorized : Nat
  debits : List Nat
  deriving FromJson, DecidableEq

structure BuildConfig where
  name : String
  enabled : Bool
  permissions : List String
  note : Option String
  deriving FromJson, DecidableEq

def responseText : String :=
  "{\"actor\":\"alice\",\"owner\":\"bob\",\"status\":200,\"body\":\"private\"}"
def response : Exchange := material% responseText
def ledger : Ledger := material% "{\"authorized\":100,\"debits\":[60,60]}"
def config : BuildConfig := material%
  "{\"name\":\"build\",\"enabled\":true,\"permissions\":[\"read\",\"write\"],\"note\":null}"

theorem response_fields : response.actor = "alice" ∧ response.owner = "bob" ∧
    response.status = 200 ∧ response.body = "private" := by decide

theorem aggregate_overcharge : ledger.authorized < ledger.debits.sum := by decide

theorem config_fields : config.enabled = true ∧
    "write" ∈ config.permissions ∧ config.note = none := by decide

/- Reference strings do not prove origin. The platform supplies its meaning
   as a regular proposition and an explicit theorem premise. -/
theorem observed_mismatch
    (Observed : String → String → String → Prop)
    (origin : Observed "capture" "revision-1" responseText) :
    Observed "capture" "revision-1" responseText ∧ response.actor ≠ response.owner :=
  ⟨origin, by decide⟩

/- Checked extraction is also a regular pure Lean function and theorem. -/
def decodeDigit : List Nat → Option Nat
  | [byte] => if 48 ≤ byte ∧ byte ≤ 57 then some (byte - 48) else none
  | _ => none

theorem digit_extraction : decodeDigit [55] = some 7 := by decide
theorem digit_mutation : decodeDigit [56] ≠ some 7 := by decide
theorem digit_truncation : decodeDigit [] = none := by rfl

def nested : List Ledger := material% "[{\"authorized\":10,\"debits\":[3,4]}]"
def signedNumber : Int := material% "-3"
def fractionalNumber : JsonNumber := material% "1.25"

theorem nested_values : nested = [⟨10, [3,4]⟩] := by decide
theorem signed_value : signedNumber = -3 := by decide
theorem fractional_value :
    fractionalNumber.mantissa = 125 ∧ fractionalNumber.exponent = 2 := by decide
