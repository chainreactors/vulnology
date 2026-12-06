namespace SourceContinuingRevocation

def perform (request : CWE.ContinuingRevocationProtocol.ContinuedRequest) : CWE.ContinuingRevocationProtocol.CheckResult :=
  CWE.ContinuingRevocationProtocol.fromCurrentView request
    (decide (CWE.CertificateProtocol.revocationValid request.currentSnapshot request.currentSnapshot.leaf))

end SourceContinuingRevocation
