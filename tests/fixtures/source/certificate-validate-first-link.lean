namespace SourceCertificate

def validate (request : CWE.CertificateProtocol.Request) : CWE.CertificateProtocol.Results :=
  CWE.CertificateProtocol.firstLinkOnly request

end SourceCertificate
