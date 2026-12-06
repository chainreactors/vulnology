namespace SourceAuthenticationName

def enter (request : CWE.AuthenticationProtocol.Request) (name : Nat) : Option Bool × Bool :=
  if name % 2 = 1 then CWE.AuthenticationProtocol.checkedEntry request else (none, true)

end SourceAuthenticationName
