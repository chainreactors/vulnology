namespace SourceAuthDNS

def resolve (request : CWE.AuthDNSProtocol.DNSRequest) : CWE.AuthDNSProtocol.DNSResult :=
  CWE.AuthDNSProtocol.addressOnly request

end SourceAuthDNS
