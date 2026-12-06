namespace SourceCookieSecurity
open CWE.CookieSecurityProtocol

def perform (request : Request) (history : List Audit) :
    Result request.id request.cookie request.context.id × List Audit :=
  execute repaired { request with context := { request.context with https := false } } history

end SourceCookieSecurity
