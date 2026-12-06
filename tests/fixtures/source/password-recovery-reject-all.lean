namespace SourcePasswordRecovery
open CWE.PasswordRecoveryProtocol

def policy : Policy := ⟨.alternate, .registered, .enforce, .temporary⟩

def recover (request : Request) : Result :=
  fail request ⟨some false, none⟩ .authenticationRejected

def execute (request : Request) (history : List Audit) : Result × List Audit :=
  CWE.PasswordRecoveryProtocol.execute recover request history

end SourcePasswordRecovery
