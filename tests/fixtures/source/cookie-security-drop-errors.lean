namespace SourceCookieSecurity
open CWE.CookieSecurityProtocol

def perform (request : Request) (history : List Audit) :
    Result request.id request.cookie request.context.id × List Audit :=
  let result := repaired request
  (result, match result with | .error _ => history | .set _ => history ++ [⟨request.cookie, result.audit⟩])

end SourceCookieSecurity
