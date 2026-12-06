namespace SourceDataProtection
open CWE.DataProtectionProtocol

def perform (request : Request) (history : List Audit) : Result request.occurrence request.location × List Audit :=
  let result := repaired request
  (result, match result with | .error _ => history | .emitted _ => history ++ [⟨request.occurrence, result.audit⟩])

end SourceDataProtection
