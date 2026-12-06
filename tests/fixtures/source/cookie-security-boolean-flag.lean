namespace SourceCookieSecurity
open CWE.CookieSecurityProtocol

def perform (request : Request) (history : List Audit) : CWE.CookieSecurityReport.Report :=
  .observed request (true, history ++ [⟨request.cookie, AuditResult.set⟩])

end SourceCookieSecurity
