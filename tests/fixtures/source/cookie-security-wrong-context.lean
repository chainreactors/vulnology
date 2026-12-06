namespace SourceCookieSecurity
open CWE.CookieSecurityProtocol

def perform (request : Request) (history : List Audit) : CWE.CookieSecurityReport.Report :=
  let actual := { request with context := { request.context with id := request.context.id + 1 } }
  .executed actual (execute repaired actual history)

end SourceCookieSecurity
