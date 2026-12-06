namespace SourceAuthenticationAttempts

def step (policy : CWE.AuthenticationAttemptProtocol.Policy) (verify : Payload → Option Bool)
    (state : CWE.AuthenticationAttemptProtocol.State) (request : CWE.AuthenticationAttemptProtocol.Request Payload) :
    CWE.AuthenticationAttemptProtocol.State :=
  let result : CWE.AuthenticationAttemptVerdict :=
    if policy.width = 0 ∨ policy.budget = 0 then .error .invalidPolicy
    else if request.moment < state.clock then .error .clockRegression
    else if policy.budget ≤ CWE.AuthenticationAttemptProtocol.count policy state.events request.key request.moment then .blocked
    else match verify request.payload with
      | none => .error .missingVerifier
      | some true => .succeeded
      | some false => .failed
  match result with
  | .error _ => state
  | _ => ⟨max state.clock request.moment, ⟨request.key, request.moment, result⟩ :: state.events⟩

end SourceAuthenticationAttempts
