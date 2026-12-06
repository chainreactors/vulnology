namespace SourceRecord

/-- Reviewed interpretation of record-bypass.ts on the same approved domain.
Nonnegative declared length does not establish consistency with actual data. -/
def validatesLength (record : CWE.ValidationExamples.Record) : Bool :=
  decide (0 ≤ record.1)

abbrev validation : CWE.InputValidation CWE.ValidationExamples.Record :=
  (CWE.ValidationExamples.consistency (fun record => some (validatesLength record))).validation

end SourceRecord
