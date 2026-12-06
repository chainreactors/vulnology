namespace SourceCertificate

def validate (request : CWE.CertificateProtocol.Request) : CWE.CertificateProtocol.Results :=
  CWE.CertificateProtocol.skipRevocation request

end SourceCertificate
