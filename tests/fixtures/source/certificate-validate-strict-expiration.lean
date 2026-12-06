namespace SourceCertificate

def validate (request : CWE.CertificateProtocol.Request) : CWE.CertificateProtocol.Results :=
  CWE.CertificateProtocol.strictExpiration request

end SourceCertificate
