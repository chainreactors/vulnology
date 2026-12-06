namespace SourcePasswordRecovery
open CWE.PasswordRecoveryProtocol

def policy : Policy := ⟨.alternate, .registered, .enforce, .temporary⟩

def recover (request : Request) : Result :=
  run originalPolicy request

def execute (request : Request) (history : List Audit) : Result × List Audit :=
  CWE.PasswordRecoveryProtocol.execute recover request history

end SourcePasswordRecovery
