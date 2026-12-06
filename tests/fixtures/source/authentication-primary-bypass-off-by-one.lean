namespace SourcePrimaryBypass

open CWE CWE.AuthenticationProtocol CWE.AuthenticationEntryProtocol CWE.AuthenticationPrimaryBypassProtocol

def enter (attempt : Attempt) (state : CopyState) : Result :=
  let check := AuthenticationProtocol.repaired attempt.request
  let initial : Memory := ⟨List.replicate state.capacity 0, if check = some true then 1 else 0⟩
  let copied :=
    if state.payload.length ≤ state.capacity + 1 then copy initial 0 state.payload
    else .error (.bounds state.payload.length state.capacity)
  ⟨some attempt, AuthenticationOutcome.gated attempt.request.claim check, copied⟩

end SourcePrimaryBypass
