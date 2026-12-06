namespace SourceCookieSecurity
open CWE.CookieSecurityProtocol

def perform (request : Request) (history : List Audit) :
    Result request.id request.cookie request.context.id × List Audit :=
  let result := match readConfiguration request.configuration with
    | .error reason => .error reason
    | .ok attributes =>
      if request.sensitive then
        if eligibilityCheck request.context attributes = some true then emit request attributes
        else .error (failureReason request attributes)
      else emit request attributes
  (result, history ++ [⟨request.cookie, result.audit⟩])

end SourceCookieSecurity
