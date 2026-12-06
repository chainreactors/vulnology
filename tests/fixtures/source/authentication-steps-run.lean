namespace SourceAuthenticationSteps

open CWE.AuthenticationProtocol CWE.AuthenticationStepProtocol

def run (request : Request) : Evaluation :=
  evaluate request [.issuer, .subject, .challenge, .verification]

end SourceAuthenticationSteps
