namespace SourceContinuingRevocation

def perform (request : CWE.ContinuingRevocationProtocol.ContinuedRequest) : CWE.ContinuingRevocationProtocol.CheckResult :=
  CWE.ContinuingRevocationProtocol.relabelledCache request

end SourceContinuingRevocation
