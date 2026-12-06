namespace SourceRecord

/-- Host-approved interpretation of record.ts on nonnegative integers, plain
immutable records and total pure calls. This is not a TypeScript interpreter. -/
def validatesLength (record : CWE.ValidationExamples.Record) : Bool :=
  decide (record.1 = record.2.length)

abbrev validation : CWE.InputValidation CWE.ValidationExamples.Record :=
  (CWE.ValidationExamples.consistency (fun record => some (validatesLength record))).validation

end SourceRecord
