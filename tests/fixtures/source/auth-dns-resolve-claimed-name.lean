namespace SourceAuthDNS

def resolve (request : CWE.AuthDNSProtocol.DNSRequest) : CWE.AuthDNSProtocol.DNSResult :=
  CWE.AuthDNSProtocol.claimedName request

end SourceAuthDNS
