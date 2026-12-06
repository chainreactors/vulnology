namespace SourceAuthenticationSteps

open CWE.AuthenticationProtocol CWE.AuthenticationStepProtocol

def run (request : Request) : Evaluation :=
  let changed := match request.credential with
    | some proof => { request with challenge := proof.challenge }
    | none => request
  evaluate changed [.issuer, .subject, .challenge, .verification]

end SourceAuthenticationSteps
