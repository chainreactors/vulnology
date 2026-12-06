namespace SourcePasswordChange
open CWE.PasswordOperationProtocol

def authenticate (context : SettingContext) (evidence : Evidence) : CWE.AuthenticationOutcome Nat :=
  CWE.PasswordOperationProtocol.authenticate context
    { evidence with alternate := evidence.alternate.map fun credential => { credential with subject := context.identity } }

def change (request : CWE.PasswordChangeProtocol.Request) : ChangeResult :=
  CWE.PasswordChangeProtocol.withAuthenticator authenticate request

def execute (request : CWE.PasswordChangeProtocol.Request) (history : List Audit) : ChangeResult × List Audit :=
  CWE.PasswordChangeProtocol.execute change request history

end SourcePasswordChange
