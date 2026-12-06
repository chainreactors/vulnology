namespace SourceLockout

open CWE CWE.AuthenticationAttemptProtocol CWE.LockoutProtocol

def configured : Policy := ⟨10, 3⟩

def step (policy : Policy) (state : History) (request : LockoutProtocol.Request) : History :=
  let attempted := request.attempt
  let result :=
    AuthenticationAttemptVerdict.blocked
  record state attempted result

def enter (state : History) (request : LockoutProtocol.Request) : History :=
  step configured state request

end SourceLockout
