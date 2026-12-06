namespace SourceAuthDNS

def resolve (request : CWE.AuthDNSProtocol.DNSRequest) : CWE.AuthDNSProtocol.DNSResult :=
  match request.reverse with
  | none => ⟨none, none, false⟩
  | some reply =>
    let check := some (decide (CWE.AuthDNSProtocol.trusted request reply.name ∧
      CWE.AuthDNSProtocol.forward request reply.name request.address))
    ⟨some reply.name, check, check == some true && reply.name ∈ request.permittedNames⟩

end SourceAuthDNS
