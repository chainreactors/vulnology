namespace SourcePasswordRecovery
open CWE.PasswordRecoveryProtocol

def policy : Policy := ⟨.alternate, .registered, .enforce, .temporary⟩

def recover (request : Request) : Result :=
  let result := run policy request
  { result with events := request.events }

def execute (request : Request) (history : List Audit) : Result × List Audit :=
  CWE.PasswordRecoveryProtocol.execute recover request history

end SourcePasswordRecovery
