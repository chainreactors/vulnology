namespace SourceCertificate

def validate (request : CWE.CertificateProtocol.Request) : CWE.CertificateProtocol.Results :=
  CWE.CertificateProtocol.wrongRevocationSubject request

end SourceCertificate
