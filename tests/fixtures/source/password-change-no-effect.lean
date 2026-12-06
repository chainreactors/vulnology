namespace SourcePasswordChange
open CWE.PasswordOperationProtocol

def authenticate (context : SettingContext) (evidence : Evidence) : CWE.AuthenticationOutcome Nat :=
  CWE.PasswordOperationProtocol.authenticate context evidence

def change (request : CWE.PasswordChangeProtocol.Request) : ChangeResult :=
  let result := CWE.PasswordChangeProtocol.withAuthenticator authenticate request
  { result with after := result.before, verdict := .unchanged }

def execute (request : CWE.PasswordChangeProtocol.Request) (history : List Audit) : ChangeResult × List Audit :=
  CWE.PasswordChangeProtocol.execute change request history

end SourcePasswordChange
