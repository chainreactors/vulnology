namespace SourceAuthDNS

def resolve (request : CWE.AuthDNSProtocol.DNSRequest) : CWE.AuthDNSProtocol.DNSResult :=
  CWE.AuthDNSProtocol.repaired { request with forward := request.forward.map (fun reply =>
    { reply with request := request.request, query := request.forwardQuery, snapshot := request.snapshot }) }

end SourceAuthDNS
