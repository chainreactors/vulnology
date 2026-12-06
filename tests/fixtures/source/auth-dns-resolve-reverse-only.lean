namespace SourceAuthDNS

def resolve (request : CWE.AuthDNSProtocol.DNSRequest) : CWE.AuthDNSProtocol.DNSResult :=
  CWE.AuthDNSProtocol.reverseOnly request

end SourceAuthDNS
