/- An LLM-proposed model. References are opaque IDs, not file paths to load. -/
namespace ModeledLedger

/-- The model interprets the authorization record as a limit of 100. -/
@[source_ref "capture:authorization"]
def authorized : Nat := 100

/-- The model treats both entries as distinct successful debits for this authorization,
    with no reversal. This interpretation must be checked against the records. -/
@[source_ref "capture:debit-1" "capture:debit-2"]
def appliedDebits : List Nat := [60, 60]

def ExceedsAuthorization : Prop := authorized < appliedDebits.sum

theorem overcharge : ExceedsAuthorization := by unfold ExceedsAuthorization; decide

/-- A general model theorem whose premises remain visible in its type. -/
theorem overcharge_if (limit first second : Nat)
    (hlimit : limit < first + second) :
    limit < ([first, second] : List Nat).sum := by
  simpa using hlimit

end ModeledLedger
