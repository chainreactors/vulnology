namespace SourceLockout

open CWE CWE.AuthenticationAttemptProtocol CWE.LockoutProtocol

def configured : Policy := ⟨10, 3⟩

def step (policy : Policy) (state : History) (request : LockoutProtocol.Request) : History :=
  let attempted := request.attempt
  let result :=
    if policy.width = 0 ∨ policy.budget = 0 then .error .invalidPolicy
    else if request.moment < state.clock then .error .clockRegression
    else if policy.budget ≤ count policy state.events (request.account + 1) request.moment then .blocked
    else match LockoutProtocol.verify request with
      | none => .error .missingVerifier
      | some true => .succeeded
      | some false => .failed
  record state attempted result

def enter (state : History) (request : LockoutProtocol.Request) : History :=
  step configured state request

end SourceLockout
