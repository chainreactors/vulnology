namespace SourceAuthenticationFactors

def check (request : CWE.AuthenticationProtocol.Request)
    (proofs : List CWE.AuthenticationFactorProtocol.Proof) : Option Bool :=
  CWE.AuthenticationFactorProtocol.repaired request proofs

end SourceAuthenticationFactors
