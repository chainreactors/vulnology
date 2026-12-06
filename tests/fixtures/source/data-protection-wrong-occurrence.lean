namespace SourceDataProtection
open CWE.DataProtectionProtocol

def perform (request : Request) (history : List Audit) : CWE.DataProtectionReport.Report :=
  let observed := wrongOccurrence request
  .observed request (observed, history ++ [⟨request.occurrence, observationAudit observed⟩])

end SourceDataProtection
