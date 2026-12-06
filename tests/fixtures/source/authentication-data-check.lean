namespace SourceAuthenticationData

def authenticate (context : CWE.AuthenticationDataProtocol.Context) (_values : CWE.AuthenticationDataProtocol.Values) : Option Bool :=
  some context.verified

end SourceAuthenticationData
