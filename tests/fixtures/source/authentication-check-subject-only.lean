namespace SourceAuthentication

def authenticate (request : CWE.AuthenticationProtocol.Request) : Option Bool :=
  some (match request.claim, request.credential with
    | some identity, some proof => decide
        (proof.subject = identity)
    | _, _ => false)

end SourceAuthentication
