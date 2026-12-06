namespace SourceAuthenticationFactors

def check (request : CWE.AuthenticationProtocol.Request)
    (proofs : List CWE.AuthenticationFactorProtocol.Proof) : Option Bool :=
  CWE.AuthenticationFactorProtocol.singleFactor request proofs

end SourceAuthenticationFactors
