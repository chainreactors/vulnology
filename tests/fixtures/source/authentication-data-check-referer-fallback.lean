namespace SourceAuthenticationData

def authenticate (context : CWE.AuthenticationDataProtocol.Context) (values : CWE.AuthenticationDataProtocol.Values) : Option Bool :=
  some (context.verified || values .referer == context.expected)

end SourceAuthenticationData
