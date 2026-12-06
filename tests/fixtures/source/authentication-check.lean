namespace SourceAuthentication

def authenticate (request : CWE.AuthenticationProtocol.Request) : Option Bool :=
  some (match request.claim, request.credential with
    | some identity, some proof => decide
        (proof.issuer = request.issuer ∧ proof.subject = identity ∧
          proof.challenge = request.challenge ∧ proof.verified = true)
    | _, _ => false)

end SourceAuthentication
