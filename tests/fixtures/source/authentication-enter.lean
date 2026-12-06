namespace SourceAuthenticationPath

def enter (request : CWE.AuthenticationProtocol.Request) (_ : Nat) : Option Bool × Bool :=
  let check := CWE.AuthenticationProtocol.repaired request
  (check, check == some true)

end SourceAuthenticationPath
