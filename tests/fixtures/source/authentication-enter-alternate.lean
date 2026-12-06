namespace SourceAuthenticationPath

def enter (request : CWE.AuthenticationProtocol.Request) (path : Nat) : Option Bool × Bool :=
  if path = 1 then (none, true) else
  let check := CWE.AuthenticationProtocol.repaired request
  (check, check == some true)

end SourceAuthenticationPath
