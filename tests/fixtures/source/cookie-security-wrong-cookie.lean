namespace SourceCookieSecurity
open CWE.CookieSecurityProtocol

def perform (request : Request) (history : List Audit) : CWE.CookieSecurityReport.Report :=
  let actual := { request with cookie := request.cookie + 1 }
  .executed actual (execute repaired actual history)

end SourceCookieSecurity
